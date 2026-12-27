import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s33170 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 88858040197222780681601030) (lf 1080981568917209174) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107553867) (lf 1022399588314824718) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 1153024869035114522) (lf 7449927759) (lf 7449927759))) (node (node (lf 1646745) (lf 98959536537605) (lf 1646745) (lf 1646745)) (node (lf 1466419) (lf 1144037459110920238) (lf 1466419) (lf 1466419)) (node (lf 48934106587159) (lf 1022424878559035428) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800631) (lf 7010609516003201613862) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 1144014369970962486) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 8412697182392592056374) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114603735) (lf 1044959921408114758) (lf 17114603735) (lf 17114603735)) (node (lf 3293443) (lf 1153042464039993412) (lf 3293443) (lf 3293443))) (node (node (lf 14832607393) (lf 1144039658604183652) (lf 14832607393) (lf 14832607393)) (node (lf 105015844192414) (lf 9372026966613175435342) (lf 105015844192414) (lf 105015844192414)) (node (lf 1892455) (lf 7010609502809062080526) (lf 1892455) (lf 1892455)) (lf 3522871))) (node (node (node (lf 1597575) (lf 3473779) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 1144046257351671920) (lf 3288670245) (lf 3288670245)) (node (lf 1504262753983479822) (lf 846758100450377748) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16175194345) (lf 7231916398394055458848) (lf 16175194345) (lf 16175194345))) (node (node (lf 1206973497100812292) (lf 119855827861550) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 33538930286629) (lf 8486340042399976734772) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134423) (lf 140752723427366) (lf 14430134423) (lf 14430134423)) (node (lf 16577798361) (lf 7231970450385677025328) (lf 16577798361) (lf 16577798361))) (node (node (lf 7896026205551489900678) (lf 113258623828046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639145) (lf 8486430117691059191866) (lf 12416639145) (lf 12416639145)) (node (lf 1008926177661403294) (lf 882786895388639244) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3293453)) (node (node (lf 10805829775) (lf 125354929586222) (lf 10805829775) (lf 10805829775)) (node (lf 1441185969646010400) (lf 1080990361923141716) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1908841) (lf 6936696429023057936404) (lf 1908841) (lf 1908841)) (lf 3178821))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123428) (lf 963872580610506798) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16174932113) (lf 1022424877619511318) (lf 16174932113) (lf 16174932113)) (node (lf 811059) (lf 8117414157129253093408) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 98961684070407) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 9371909858729212428340) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272279) (lf 1022421581366280248) (lf 15101272279) (lf 15101272279)) (node (lf 1108019664322756792) (lf 1153049059767681072) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14563877015) (lf 126452897726548) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276715) (lf 8412697184591615311930) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272225) (lf 855780690384781324) (lf 15101272225) (lf 15101272225)) (lf 3326231)) (node (node (lf 10805829785) (lf 100066162016310) (lf 10805829785) (lf 10805829785)) (node (lf 1026930679425286276) (lf 9371954915616207143002) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145161) (lf 1153049057888632852) (lf 16175145161) (lf 16175145161)) (lf 3375445))) (node (node (node (lf 598041) (lf 102265185689658) (lf 598041) (lf 598041)) (node (lf 12617908394) (lf 125351037141038) (lf 12617908394) (lf 12617908394)) (node (lf 14698569923) (lf 1022420480244023328) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 1153018272636338212) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 837769595174993974) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 8855274924974350483510) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14698569883) (lf 1044938474623098940) (lf 14698569883) (lf 14698569883)) (node (lf 210015244632126) (lf 1153029269363392572) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 14698111123) (lf 1035947769988956250) (lf 14698111123) (lf 14698111123)) (node (lf 1548469) (lf 1008919572671791182) (lf 1548469) (lf 1548469)) (node (lf 1876195) (lf 6124994650483552600078) (lf 1876195) (lf 1876195)) (lf 3211559)) (node (node (lf 10773132748219717271556) (lf 1144016570537721914) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5973286983) (lf 124804502028300) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 1153018271696814102) (lf 1958059) (lf 1958059)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3342697) (lf 155659) (lf 155659)) (node (lf 127005875314855) (lf 1035947771666677850) (lf 127005875314855) (lf 127005875314855)) (node (lf 1794251) (lf 1022413881966198798) (lf 1794251) (lf 1794251)) (node (lf 7449731119) (lf 6493992592248802672672) (lf 7449731119) (lf 7449731119))) (node (node (lf 1006739467) (lf 100064618266670) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 1144040757645852718) (lf 12282405043) (lf 12282405043)) (node (lf 12617969311018801217558) (lf 1044959919126413348) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2089207) (lf 1153025969352065062) (lf 2089207) (lf 2089207))) (node (node (lf 10256777044238889312262) (lf 963872583899070522) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076626847213796245654) (lf 8412724203990356328502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114603679) (lf 1044959922616074328) (lf 17114603679) (lf 17114603679)) (node (lf 3547567) (lf 1153042464174211142) (lf 3547567) (lf 3547567))) (node (node (lf 990895282853200020) (lf 1144040758115811430) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 139650796011678) (lf 1144031961552699476) (lf 139650796011678) (lf 139650796011678)) (node (lf 108203214782563297027211302) (lf 1153029266276384782) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3326265))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 981883680853491758) (lf 7046832169) (lf 7046832169)) (node (lf 16040714439) (lf 1022435872601735188) (lf 16040714439) (lf 16040714439)) (node (lf 141303419314353) (lf 8560081971703559094304) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 9961448974183116652550) (lf 126452763508782) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93089501971846011145191444) (lf 8265069185507607035956) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116066455) (lf 1022420481317765168) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985305) (lf 8560136023695180660784) (lf 17248985305) (lf 17248985305))) (node (node (lf 2214797335) (lf 1008919575289135182) (lf 2214797335) (lf 2214797335)) (node (lf 833265998702641304) (lf 1008908577555513402) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1144034166482518174) (lf 792718200033984524) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3260687)) (node (node (lf 10671579287) (lf 819754098831573044) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 8412697199984778100822) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227529) (lf 1153012774004375572) (lf 62129454227529) (lf 62129454227529)) (lf 3293509))) (node (node (node (lf 581639) (lf 117656804573189) (lf 581639) (lf 581639)) (node (lf 3959775243) (lf 1035930175722176558) (lf 3959775243) (lf 3959775243)) (node (lf 1843345) (lf 140754333909014) (lf 1843345) (lf 1843345)) (node (lf 2056437) (lf 7305766425083811184672) (lf 2056437) (lf 2056437))) (node (node (lf 1187983) (lf 981883683873701940) (lf 1187983) (lf 1187983)) (node (lf 134702322458773) (lf 8855419039062914973748) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272217) (lf 1044959920468590648) (lf 15101272217) (lf 15101272217)) (node (lf 2056411) (lf 8117423177522647384120) (lf 2056411) (lf 2056411))) (node (node (lf 12416458905) (lf 139647037456468) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 8412724206189379584058) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305049) (lf 140749836845068) (lf 15101305049) (lf 15101305049)) (lf 3277083)) (node (node (lf 15100813457) (lf 1026920781202620470) (lf 15100813457) (lf 15100813457)) (node (lf 98530627489893313900199942) (lf 8855473103149164445786) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 6789122477532624715798) (lf 893027) (lf 893027)) (lf 3178841))) (node (node (node (lf 1187975) (lf 10604306516) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 981902372551442478) (lf 26941189316623) (lf 26941189316623)) (node (lf 46734814781461) (lf 1022424878290599968) (lf 46734814781461) (lf 46734814781461)) (node (lf 958565) (lf 1153024869706203172) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 100064618512438) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 8412643139197063512118) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817045) (lf 140754334220348) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304358887615) (lf 1153040264479834172) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 102815008776339) (lf 1144034161046044762) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341883) (lf 8855401038958056620110) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 6493974567954688507918) (lf 1876069) (lf 1876069)) (lf 3326247)) (node (node (lf 12148056227) (lf 1008919576832639054) (lf 12148056227) (lf 12148056227)) (node (lf 7047159881) (lf 124805575901196) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 1153025968278323222) (lf 2056363) (lf 2056363)) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 1035951070201561184) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504387) (lf 1022425976594284558) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 6494001599448057430048) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812062219) (lf 113258757996590) (lf 1812062219) (lf 1812062219)) (node (lf 12550856883) (lf 8486322028001467220020) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748167) (lf 1022418281623388198) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 1153042462026727462) (lf 17114783975) (lf 17114783975))) (node (node (lf 118209782161559) (lf 1026922978548154426) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655861) (lf 8486529194683838267446) (lf 3825655861) (lf 3825655861)) (node (lf 17114554575) (lf 140753059471464) (lf 17114554575) (lf 17114554575)) (node (lf 3227913) (lf 1153049062720471132) (lf 3227913) (lf 3227913))) (node (node (lf 88521357615255) (lf 98966650126382) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228325425) (lf 1144034160575987796) (lf 4228325425) (lf 4228325425)) (node (lf 135805324288167) (lf 1153049057485979662) (lf 135805324288167) (lf 135805324288167)) (lf 3473723))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 12416524455) (lf 927841584031383598) (lf 12416524455) (lf 12416524455)) (node (lf 13893198023) (lf 140754333892628) (lf 13893198023) (lf 13893198023)) (node (lf 974965) (lf 7969822190140798730272) (lf 974965) (lf 974965))) (node (node (lf 7600770206283894702214) (lf 139646903238702) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103916265447603) (lf 1008905279020630068) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332287348809) (lf 1022425978875985968) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443449529) (lf 1153025970023153712) (lf 16443449529) (lf 16443449529))) (node (node (lf 3825410069) (lf 119855693643860) (lf 3825410069) (lf 3825410069)) (node (lf 11584834534455804051498) (lf 1144016568389894202) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1585320401323098144) (lf 855771894291628044) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3277077)) (node (node (lf 10671546511) (lf 963869286907691060) (lf 10671546511) (lf 10671546511)) (node (lf 14161633475) (lf 9371954913417183887446) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404901) (lf 1153018271562596372) (lf 132506789404901) (lf 132506789404901)) (lf 3227975))) (node (node (node (lf 1630343) (lf 10604306478) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 963883575726948398) (lf 12550758563) (lf 12550758563)) (node (lf 1080987069697294480) (lf 140747823931418) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2056439) (lf 1153025968949411872) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1026919677798285319) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 9371954894725486215220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558296054712647706) (lf 1022421581634715708) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 208914994790460) (lf 1153040264211398712) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1269787) (lf 1035945570965700694) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 8486529196882861523002) (lf 1548349) (lf 1548349)) (node (lf 17248821465) (lf 140750642249740) (lf 17248821465) (lf 17248821465)) (lf 3244321)) (node (node (lf 11208532131) (lf 927843788423544890) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 9371972933313251541088) (lf 127008023109831) (lf 127008023109831)) (node (lf 909387) (lf 1153009475603660822) (lf 909387) (lf 909387)) (lf 3293529))) (node (node (node (lf 1187973) (lf 123155906617440) (lf 1187973) (lf 1187973)) (node (lf 1450033) (lf 1008926169741606958) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 1044959918857977888) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564533) (lf 6936768496512700645414) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182836929063844724740) (lf 1008906381015384118) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802505339063) (lf 1008906378532257846) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305051) (lf 140754334236734) (lf 15101305051) (lf 15101305051)) (node (lf 17249067249) (lf 1153029269497610302) (lf 17249067249) (lf 17249067249))) (node (node (lf 10805797013) (lf 1035951068523839584) (lf 10805797013) (lf 10805797013)) (node (lf 34638576148527) (lf 8855419053356566134862) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076771388835266596) (lf 1153009475066789902) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522863)) (node (node (lf 15369314469) (lf 1144027565653999694) (lf 15369314469) (lf 15369314469)) (node (lf 15638012103) (lf 103360737280012) (lf 15638012103) (lf 15638012103)) (node (lf 925805) (lf 1153049058022850582) (lf 925805) (lf 925805)) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 1080989265498603620) (lf 2751782949) (lf 2751782949)) (node (lf 1810629) (lf 1022405086275698708) (lf 1810629) (lf 1810629)) (node (lf 1974385) (lf 1153012774809681952) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 117656670355502) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 7896044232040197341236) (lf 12550824083) (lf 12550824083)) (node (lf 14564384919) (lf 1022424878693253158) (lf 14564384919) (lf 14564384919)) (node (lf 16577781943) (lf 8117396151526836600880) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782210711) (lf 1080966174076698682) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511025036863824265240) (lf 9372026953419035902006) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14430101663) (lf 990869989521211404) (lf 14430101663) (lf 14430101663)) (lf 3178765)) (node (node (lf 88521357582479) (lf 10603888686) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094107681) (lf 1144037459110920276) (lf 4094107681) (lf 4094107681)) (node (lf 9076870068535266394310) (lf 1153003977911222292) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375425))) (node (node (node (lf 565253) (lf 3539325) (lf 565253) (lf 565253)) (node (lf 15637749925) (lf 1080963973643681838) (lf 15637749925) (lf 15637749925)) (node (lf 1974479) (lf 1022418280549646358) (lf 1974479) (lf 1974479)) (node (lf 974947) (lf 7010609512704666730528) (lf 974947) (lf 974947))) (node (node (lf 1140973581) (lf 837768495663366196) (lf 1140973581) (lf 1140973581)) (node (lf 103915996995733) (lf 8043744285419708792884) (lf 103915996995733) (lf 103915996995733)) (node (lf 103971162662587912732344344) (lf 140752723509296) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 15638143161) (lf 8560181059691454447664) (lf 15638143161) (lf 15638143161))) (node (node (lf 5973155865) (lf 125353251864660) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559987) (lf 8486466146488078221370) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843421) (lf 792724797103849484) (lf 1843421) (lf 1843421)) (lf 3211543)) (node (node (lf 1318945) (lf 1080962877219536948) (lf 1318945) (lf 1318945)) (node (lf 11953940559313576148996) (lf 9372026971011221946454) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257865) (lf 1153029266679037972) (lf 15638257865) (lf 15638257865)) (lf 3408207))) (node (node (node (lf 204817) (lf 100066162434102) (lf 204817) (lf 204817)) (node (lf 12684976293) (lf 1080977167783411758) (lf 12684976293) (lf 12684976293)) (node (lf 6107619411) (lf 1022413883174158368) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 1153012775078117412) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 1080962875541815348) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930775) (lf 837769591886659638) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832853203) (lf 891816086956720188) (lf 14832853203) (lf 14832853203)) (node (lf 2089087) (lf 7969849227131725791292) (lf 2089087) (lf 2089087))) (node (node (lf 10671579275) (lf 1008926172224684122) (lf 10671579275) (lf 10671579275)) (node (lf 499765) (lf 9371981919621785370682) (lf 499765) (lf 499765)) (node (lf 827491) (lf 1044956066809085964) (lf 827491) (lf 827491)) (lf 3227941)) (node (node (lf 12013854883) (lf 1008908581716361274) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 9371981942711529554020) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13355938164704931299370) (lf 1153012774138593302) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3440987))) (node (node (node (lf 1253521) (lf 131951999623280) (lf 1253521) (lf 1253521)) (node (lf 11216124826914795094032) (lf 1144034160575987758) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102762974726248130400632852) (lf 1022413883442593828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547829) (lf 7010591501604692099110) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268876947) (lf 1035927978913873974) (lf 10268876947) (lf 10268876947)) (node (lf 105015642841255) (lf 8265105215404137693238) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101288655) (lf 1044959921273897028) (lf 15101288655) (lf 15101288655)) (node (lf 3162371) (lf 1153042463637340222) (lf 3162371) (lf 3162371))) (node (node (lf 14832328853) (lf 1144037459715145824) (lf 14832328853) (lf 14832328853)) (node (lf 105015911309471) (lf 8855446074954330406990) (lf 105015911309471) (lf 105015911309471)) (node (lf 134705543946405) (lf 7010555459613533536270) (lf 134705543946405) (lf 134705543946405)) (lf 3522869)) (node (node (lf 30239724216359) (lf 126454441230420) (lf 30239724216359) (lf 30239724216359)) (node (lf 1777865) (lf 124809065988108) (lf 1777865) (lf 1777865)) (node (lf 8523751535) (lf 6936768489915630878746) (lf 8523751535) (lf 8523751535)) (lf 3424615))))) (node (node (node (node (node (lf 155655) (lf 3228009) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 1144031963700510806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107521035) (lf 1022405085873045518) (lf 6107521035) (lf 6107521035)) (node (lf 7449927727) (lf 1153030366593335322) (lf 7449927727) (lf 7449927727))) (node (node (lf 1646761) (lf 98964972404782) (lf 1646761) (lf 1646761)) (node (lf 3691421747) (lf 1080989262411497518) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1022425978070679588) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 8117414160427787976742) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256632912558071889926) (lf 927843786880041018) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 7010591510958326464662) (lf 8486484158687564480566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101255839) (lf 140752723689542) (lf 15101255839) (lf 15101255839)) (node (lf 3416479) (lf 1153049061109858372) (lf 3416479) (lf 3416479))) (node (node (lf 14832607381) (lf 1144039658134208519) (lf 14832607381) (lf 14832607381)) (node (lf 139650796044470) (lf 1008923970718318676) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731273252903) (lf 8117414147233648443406) (lf 57731273252903) (lf 57731273252903)) (lf 3178809))) (node (node (node (lf 1204363) (lf 3539315) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 837768490630152238) (lf 3825541157) (lf 3825541157)) (node (lf 12322920480632667160590) (lf 1022420479438716948) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17248952559) (lf 7305703374689027883040) (lf 17248952559) (lf 17248952559))) (node (node (lf 147335430619140) (lf 123154228576302) (lf 147335430619140) (lf 147335430619140)) (node (lf 33538930286613) (lf 8855274923874838855732) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 140754334040102) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577798329) (lf 7305757426680649449520) (lf 16577798329) (lf 16577798329))) (node (node (lf 7896026205551422750854) (lf 113258758045774) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639129) (lf 8855364999165921312826) (lf 12416639129) (lf 12416639129)) (node (lf 1144037465285902494) (lf 140747420631052) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 3162383)) (node (node (lf 12819112095) (lf 126454441230382) (lf 12819112095) (lf 12819112095)) (node (lf 1441185969645944864) (lf 1144040757645852756) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 62129454243941) (lf 7010483405318030360596) (lf 62129454243941) (lf 62129454243941)) (lf 3195205))) (node (node (node (lf 122887) (lf 3473791) (lf 122887) (lf 122887)) (node (lf 1400875) (lf 981886979388424238) (lf 1400875) (lf 1400875)) (node (lf 1843401) (lf 1022425977131155478) (lf 1843401) (lf 1843401)) (node (lf 679987) (lf 8560136014899087638560) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 98965106884660) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025317) (lf 8265123228703135580212) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384969) (lf 1022424879901212728) (lf 14564384969) (lf 14564384969)) (node (lf 1153056760108089528) (lf 7010609525898806263864) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10805780629) (lf 131950321729620) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 8486484160886587736122) (lf 105015911276699) (lf 105015911276699)) (node (lf 2105569) (lf 882802288551657484) (lf 2105569) (lf 2105569)) (lf 3162395)) (node (node (lf 10805829777) (lf 963870386419318838) (lf 10805829777) (lf 10805829777)) (node (lf 1630279) (lf 8486529214475047567450) (lf 1630279) (lf 1630279)) (node (lf 16175145129) (lf 6493947550754970746902) (lf 16175145129) (lf 16175145129)) (lf 3424597))) (node (node (node (lf 598057) (lf 113260301967438) (lf 598057) (lf 598057)) (node (lf 12617859236) (lf 126450682986542) (lf 12617859236) (lf 12617859236)) (node (lf 14698569875) (lf 1130506871300915232) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 8560118002699601379364) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 837769595309211702) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 9371783759039157452854) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698504347) (lf 1044959920737026108) (lf 14698504347) (lf 14698504347)) (node (lf 1720444884563640382) (lf 8117459208518689669180) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12550627467) (lf 1035947770123173978) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 1080977167783460942) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 1153003977508569102) (lf 1892579) (lf 1892579)) (lf 3227943)) (node (node (lf 10773348921001831055364) (lf 113260301549646) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047028807) (lf 124804636262412) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 7010609507207108591638) (lf 1859787) (lf 1859787)) (lf 3375457)))) (node (node (node (node (lf 286731) (lf 3359083) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 1080983767940464730) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663115) (lf 1022418280012775438) (lf 1663115) (lf 1663115)) (node (lf 16175194343) (lf 6936714450018637217824) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812045835) (lf 102263507337262) (lf 1812045835) (lf 1812045835)) (node (lf 12550840499) (lf 1144046255204073518) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713788950) (lf 140752723410980) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023655) (lf 1153029267886997542) (lf 2023655) (lf 2023655))) (node (node (lf 10256777044238822162438) (lf 981886982274367546) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 8486511180285328752694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698602703) (lf 140752723837016) (lf 14698602703) (lf 14698602703)) (node (lf 3383707) (lf 1153049061244076102) (lf 3383707) (lf 3383707))) (node (node (lf 120958896832666) (lf 1144040758250029158) (lf 120958896832666) (lf 120958896832666)) (node (lf 4228358201) (lf 1008926169741606996) (lf 4228358201) (lf 4228358201)) (node (lf 131407277777095) (lf 1153030365788028942) (lf 131407277777095) (lf 131407277777095)) (lf 3359035))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 1008905279020367918) (lf 7046897705) (lf 7046897705)) (node (lf 13893165199) (lf 1022438071625023508) (lf 13893165199) (lf 13893165199)) (node (lf 16175145137) (lf 1153018272367902752) (lf 16175145137) (lf 16175145137))) (node (node (lf 9961593089371192508422) (lf 126452897726510) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93091568025198314593337380) (lf 8855364995867386429492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 1130506872374657072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248985273) (lf 1153024870511509552) (lf 17248985273) (lf 17248985273))) (node (node (lf 3825410071) (lf 1144027563976278094) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 1026922976333430842) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 140747823333388) (lf 1843297) (lf 1843297)) (lf 3178773)) (node (node (lf 10671579279) (lf 837768497341087796) (lf 10671579279) (lf 10671579279)) (node (lf 14161584323) (lf 8855419057754612645974) (lf 14161584323) (lf 14161584323)) (node (lf 13282128667113555558440) (lf 6789194534027151147028) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342661))) (node (node (node (lf 1171591) (lf 139647037456389) (lf 1171591) (lf 1171591)) (node (lf 1400995) (lf 1080966172666970158) (lf 1400995) (lf 1400995)) (node (lf 1974417) (lf 828747000475746330) (lf 1974417) (lf 1974417)) (node (lf 2007267) (lf 7969849211738563002400) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 1008905281503756340) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 9371927873127721943092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008925627905540248) (lf 140752723574840) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056379) (lf 1153025970560024632) (lf 2056379) (lf 2056379))) (node (node (lf 14563942553) (lf 981902375571374166) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 8486511182484352008250) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890961569) (lf 855787287454646284) (lf 123709890961569) (lf 123709890961569)) (lf 3293467)) (node (node (lf 1008894837821472912) (lf 1035927980457377846) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 98531217821732469624815622) (lf 9372026973210245202010) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 6936696430122569564182) (lf 893003) (lf 893003)) (lf 3211609))) (node (node (node (lf 1253511) (lf 117658348478550) (lf 1253511) (lf 1253511)) (node (lf 34637904994319) (lf 1008923970718318638) (lf 34637904994319) (lf 34637904994319)) (node (lf 51133264076869) (lf 1022425977802244128) (lf 51133264076869) (lf 51133264076869)) (node (lf 958549) (lf 1153025969217847332) (lf 958549) (lf 958549))) (node (node (lf 14161240211) (lf 963870384875814966) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 8855364996966898057270) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321755) (lf 1022424880303865918) (lf 6510321755) (lf 6510321755)) (node (lf 17249067199) (lf 8560280145480326545468) (lf 17249067199) (lf 17249067199))) (node (node (lf 102815008776331) (lf 1144034161180262490) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228309039) (lf 9371909873022863589454) (lf 4228309039) (lf 4228309039)) (node (lf 57731139018789) (lf 6936696425724523053070) (lf 57731139018789) (lf 57731139018789)) (lf 3408175)) (node (node (lf 15369281699) (lf 1026933975342153806) (lf 15369281699) (lf 15369281699)) (node (lf 13490512069) (lf 124805710135308) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 1153030366324899862) (lf 1663147) (lf 1663147)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (node (lf 1035927981128999046) (lf 1080987066475348064) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14698504331) (lf 1044959917650018318) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 6936723457217891975200) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403045515) (lf 8926167086) (lf 10403045515) (lf 10403045515)) (node (lf 12282388643) (lf 9371765743541136310324) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748119) (lf 846767996055027750) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 1153049059096592422) (lf 17114783959) (lf 17114783959))) (node (node (lf 100615985488019) (lf 1026922978682372154) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655849) (lf 8855464076158700388406) (lf 3825655849) (lf 3825655849)) (node (lf 14698537119) (lf 140754334580840) (lf 14698537119) (lf 14698537119)) (lf 3260681)) (node (node (lf 88521357615247) (lf 100066161770542) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228325409) (lf 1026943867054456916) (lf 4228325409) (lf 4228325409)) (node (lf 128108608413863) (lf 5903633724897170210836) (lf 128108608413863) (lf 128108608413863)) (lf 3506491))) (node (node (node (lf 106501) (lf 3441021) (lf 106501) (lf 106501)) (node (lf 15637749927) (lf 981884780365135918) (lf 15637749927) (lf 15637749927)) (node (lf 13893165199) (lf 1022405086409916438) (lf 13893165199) (lf 13893165199)) (node (lf 958563) (lf 8117396142730743578656) (lf 958563) (lf 958563))) (node (node (lf 927820697673220230) (lf 139647037456430) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973740197) (lf 1026919677798547508) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348761) (lf 1022438073504071728) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248887001) (lf 7305793455477668479024) (lf 17248887001) (lf 17248887001))) (node (node (lf 5972893717) (lf 119855827861588) (lf 5972893717) (lf 5972893717)) (node (lf 11584834534455804051482) (lf 8043744288718243676218) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 193520556802080) (lf 140748226035724) (lf 193520556802080) (lf 193520556802080)) (lf 3293461)) (node (node (lf 12819095703) (lf 981883685417205812) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 8855464093750886432854) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257893) (lf 7010609506107596963860) (lf 15638257893) (lf 15638257893)) (lf 3260743))) (node (node (node (lf 204807) (lf 98966650126341) (lf 204807) (lf 204807)) (node (lf 12550758539) (lf 981897974504865838) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 140752723329050) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 1153042461624074272) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 1026919680147488820) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 9371972909123995729972) (lf 1499191) (lf 1499191)) (node (lf 1558296054712582170) (lf 1130507972691607612) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 208914994659388) (lf 1153042463234687032) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 1270046982567772170) (lf 1035945571099918422) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4094124085) (lf 8855464078357723643962) (lf 4094124085) (lf 4094124085)) (node (lf 15101272225) (lf 990900775847247884) (lf 15101272225) (lf 15101272225)) (lf 3277089)) (node (node (lf 11476967587) (lf 102265185271866) (lf 11476967587) (lf 11476967587)) (node (lf 7896134315035445444742) (lf 8855473106447699329120) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 6493992586751244533782) (lf 909355) (lf 909355)) (lf 3342681))) (node (node (node (lf 1253509) (lf 125354929856612) (lf 1253509) (lf 1253509)) (node (lf 7583703087) (lf 1026940568519524398) (lf 7583703087) (lf 7583703087)) (node (lf 64327672045589) (lf 140752723378208) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852433461) (lf 8560081975002093977638) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182981044251920580612) (lf 1008906381149601846) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 1026920777310175286) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810651) (lf 1022425980218163268) (lf 1810651) (lf 1810651)) (node (lf 17249067233) (lf 1153030369009254462) (lf 17249067233) (lf 17249067233))) (node (node (lf 12684894363) (lf 1035951068658057312) (lf 12684894363) (lf 12684894363)) (node (lf 69823216705591) (lf 9371927887421373104206) (lf 69823216705591) (lf 69823216705591)) (node (lf 134705812644037) (lf 1153011674090078222) (lf 134705812644037) (lf 134705812644037)) (lf 3309873)) (node (node (lf 15369412773) (lf 119857371365460) (lf 15369412773) (lf 15369412773)) (node (lf 1646789) (lf 124807186710540) (lf 1646789) (lf 1646789)) (node (lf 893029) (lf 6493974574551758274586) (lf 893029) (lf 893029)) (lf 3424613)))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 1144039660281905252) (lf 3288670247) (lf 3288670247)) (node (lf 14765605060) (lf 1022407285298987028) (lf 14765605060) (lf 14765605060)) (node (lf 1657386792662171752) (lf 6789194540624220913696) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624369291) (lf 117653515911175) (lf 13624369291) (lf 13624369291)) (node (lf 6863008549520194945170) (lf 8043618184630142189620) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415303) (lf 1022425978204897318) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 8560118009296671146032) (lf 16577650871) (lf 16577650871))) (node (node (lf 6715326495144419672198) (lf 1080966174210916410) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974313) (lf 927843783457488954) (lf 101717107974313) (lf 101717107974313)) (node (lf 17114521759) (lf 140747017928716) (lf 17114521759) (lf 17114521759)) (lf 3195149)) (node (node (lf 105014166282391) (lf 117658348077102) (lf 105014166282391) (lf 105014166282391)) (node (lf 4094042145) (lf 1035953265466703956) (lf 4094042145) (lf 4094042145)) (node (lf 9076870068535266394278) (lf 1153006176934510612) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408193))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 12416589993) (lf 1144014369366392878) (lf 12416589993) (lf 12416589993)) (node (lf 1695889) (lf 846759199962005526) (lf 1695889) (lf 1695889)) (node (lf 974931) (lf 7231970441589584003104) (lf 974931) (lf 974931))) (node (node (lf 2214731791) (lf 837768495797583924) (lf 2214731791) (lf 2214731791)) (node (lf 99517816152213) (lf 8265105214304626065460) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691760790363645214744) (lf 140754334122032) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1153056760913527000) (lf 1153030368069730352) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10268893333) (lf 125351037140999) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559979) (lf 8855401027962940342330) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248821469) (lf 990883183660941324) (lf 17248821469) (lf 17248821469)) (lf 3227927)) (node (node (lf 6509830169) (lf 1144013272002838580) (lf 6509830169) (lf 6509830169)) (node (lf 97926681115941660810297348) (lf 8412724223781565628506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145189) (lf 1153030366190682132) (lf 16175145189) (lf 16175145189)) (lf 3440975))) (node (node (node (lf 335889) (lf 102265185058821) (lf 335889) (lf 335889)) (node (lf 12685025445) (lf 1144027563506122798) (lf 12685025445) (lf 12685025445)) (node (lf 14698602707) (lf 1130500274231050272) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 6789194542823244169252) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 1080962875676033076) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 8043618185729653817398) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853195) (lf 972880880249536572) (lf 14832853195) (lf 14832853195)) (node (lf 210015244697710) (lf 8117423179721670639676) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12550660251) (lf 1008926172358901850) (lf 12550660251) (lf 12550660251)) (node (lf 12685107381) (lf 9372026955618059157562) (lf 12685107381) (lf 12685107381)) (node (lf 843875) (lf 140752253059084) (lf 843875) (lf 843875)) (lf 3260709)) (node (node (lf 12013887651) (lf 1026922980225876026) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 9372026978707803340900) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958115) (lf 6789194535126662774806) (lf 1958115) (lf 1958115)) (lf 3473755))) (node (node (node (lf 1384593) (lf 131951999639664) (lf 1384593) (lf 1384593)) (node (lf 16174686377) (lf 1026943867054456878) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726246480931749908) (lf 1022418281489170468) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 7231952430489609371686) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 1080963975053443126) (lf 12147925139) (lf 12147925139)) (node (lf 105015642841239) (lf 8412679167994082541622) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114603739) (lf 140752723673156) (lf 17114603739) (lf 17114603739)) (node (lf 3195139) (lf 1153049060707205182) (lf 3195139) (lf 3195139))) (node (node (lf 14832607387) (lf 1035953267547095140) (lf 14832607387) (lf 14832607387)) (node (lf 140200551866551) (lf 9371954909019137376334) (lf 140200551866551) (lf 140200551866551)) (node (lf 1099005867797004484) (lf 7969786151448175050766) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3408183)) (node (node (lf 56628540153895) (lf 131951999451220) (lf 56628540153895) (lf 56628540153895)) (node (lf 1908937) (lf 127558583386124) (lf 1908937) (lf 1908937)) (node (lf 7584211023) (lf 1153018271965249562) (lf 7584211023) (lf 7584211023)) (lf 3457383))))) (node (node (node (node (node (lf 286727) (lf 3260777) (lf 286727) (lf 286727)) (node (lf 88859811120682653817520134) (lf 1008926173902405722) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695947) (lf 1022407284896333838) (lf 1695947) (lf 1695947)) (node (lf 8523735119) (lf 1153042461221421082) (lf 8523735119) (lf 8523735119))) (node (node (lf 7379454317793767374980) (lf 98965106622510) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959857203) (lf 1144039658134208558) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 1022435873675477028) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 1153024869840420902) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777027746147745798) (lf 102263507550266) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653869361651925158) (lf 8855419040162426601526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114603727) (lf 140754334302278) (lf 17114603727) (lf 17114603727)) (node (lf 3449251) (lf 8560262136579375169606) (lf 3449251) (lf 3449251))) (node (node (lf 103364831690900) (lf 1144039658738401380) (lf 103364831690900) (lf 103364831690900)) (node (lf 1144019321196298398) (lf 1026938369496236116) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 108203214782563847118798918) (lf 1153024868229808142) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211577))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 927840484519739438) (lf 7046766629) (lf 7046766629)) (node (lf 13893198023) (lf 1022421578950361108) (lf 13893198023) (lf 13893198023)) (node (lf 16175194289) (lf 7969786161343779700768) (lf 16175194289) (lf 16175194289))) (node (node (lf 147335631970308) (lf 123154362794030) (lf 147335631970308) (lf 147335631970308)) (node (lf 31339638464533) (lf 9371783757939645825076) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430036119) (lf 1022418282294476848) (lf 14430036119) (lf 14430036119)) (node (lf 16577667257) (lf 7969840213335401267248) (lf 16577667257) (lf 16577667257))) (node (node (lf 1253401) (lf 963883579015348302) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 9371873833230728282170) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465285836958) (lf 792716001010696204) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3211535)) (node (node (lf 87421577519247) (lf 131951999451182) (lf 87421577519247) (lf 87421577519247)) (node (lf 1597507) (lf 1144046255204073556) (lf 1597507) (lf 1597507)) (node (lf 62129454243913) (lf 1153009475469443092) (lf 62129454243913) (lf 62129454243913)) (lf 3227973))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 1008908577555300398) (lf 3959808043) (lf 3959808043)) (node (lf 1974473) (lf 1044959918186889238) (lf 1974473) (lf 1974473)) (node (lf 13651122103079349665842) (lf 1153024869437767712) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805715087) (lf 963869285229969460) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025301) (lf 8412697181293080428596) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384921) (lf 1022425979412856888) (lf 14564384921) (lf 14564384921)) (node (lf 1153055660596461752) (lf 8117414170323392626744) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12416393365) (lf 131950455947348) (lf 12416393365) (lf 12416393365)) (node (lf 105015911211163) (lf 8855419042361449857082) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843361) (lf 891809487940616204) (lf 1843361) (lf 1843361)) (lf 3195163)) (node (node (lf 15100813471) (lf 981884784928833590) (lf 15100813471) (lf 15100813471)) (node (lf 47834058006599) (lf 8855464095949909688410) (lf 47834058006599) (lf 47834058006599)) (node (lf 8855486620552901755048) (lf 1153006177068728342) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424599))) (node (node (node (lf 79791760605869320014184452) (lf 10603888645) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12617908388) (lf 131948912214062) (lf 12617908388) (lf 12617908388)) (node (lf 981902380672499858) (lf 1022421579755667488) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056518695862450) (lf 7010609514903689986084) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 927841587722567734) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 8043708257722201391158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224362949183415074970) (lf 140750105632828) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249067255) (lf 1153030368875036732) (lf 17249067255) (lf 17249067255))) (node (node (lf 14698111115) (lf 1080983766262743130) (lf 14698111115) (lf 14698111115)) (node (lf 4228341815) (lf 1144027563506171982) (lf 4228341815) (lf 4228341815)) (node (lf 1859779) (lf 6493947546356924235790) (lf 1859779) (lf 1859779)) (lf 3260711)) (node (node (lf 88255274414891845003001860) (lf 963883580558852174) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 124804904730636) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 8117414151631694954518) (lf 1859755) (lf 1859755)) (lf 3408225)))) (node (node (node (node (lf 548875) (lf 3457387) (lf 548875) (lf 548875)) (node (lf 819747502366670982) (lf 1144034162723766362) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893198019) (lf 846754801915494414) (lf 13893198019) (lf 13893198019)) (node (lf 17114734831) (lf 7010501426313609642016) (lf 17114734831) (lf 17114734831))) (node (node (lf 2885787659) (lf 102263641554990) (lf 2885787659) (lf 2885787659)) (node (lf 12148170915) (lf 8264961099116549947444) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 140754334023716) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023639) (lf 1153030367398641702) (lf 2023639) (lf 2023639))) (node (node (lf 100615985504407) (lf 981886982408585274) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 8855446061760190873654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114554583) (lf 140754334449752) (lf 17114554583) (lf 17114554583)) (node (lf 3178761) (lf 1153042465382170712) (lf 3178761) (lf 3178761))) (node (node (lf 120958896783508) (lf 1144046255673950320) (lf 120958896783508) (lf 120958896783508)) (node (lf 4228358193) (lf 1026940568519524436) (lf 4228358193) (lf 4228358193)) (node (lf 131407277777063) (lf 1153040261392826382) (lf 131407277777063) (lf 131407277777063)) (lf 3391803))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 1144013269854748718) (lf 11342766245) (lf 11342766245)) (node (lf 1958095) (lf 1044959918052671508) (lf 1958095) (lf 1958095)) (node (lf 17248952497) (lf 6936804522011184791584) (lf 17248952497) (lf 17248952497))) (node (node (lf 9961593105863934074886) (lf 131950321729582) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 93091568025198314593337364) (lf 9371873829932193398836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 1022421580829409328) (lf 1777753) (lf 1777753)) (node (lf 16443580633) (lf 7969849220534656024624) (lf 16443580633) (lf 16443580633))) (node (node (lf 5972893719) (lf 1144027564110495822) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 1035930175722389562) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555800609) (lf 792721498568917004) (lf 53332555800609) (lf 53332555800609)) (lf 3195157)) (node (node (lf 12819095707) (lf 927840489888661556) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 8486511197877514797142) (lf 13624729795) (lf 13624729795)) (node (lf 13282160193960348811304) (lf 6936768486617095995412) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3162439))) (node (node (node (lf 1237127) (lf 10604290094) (lf 1237127) (lf 1237127)) (node (lf 1532075) (lf 1144016568389681198) (lf 1532075) (lf 1532075)) (node (lf 16175079625) (lf 846761398985261082) (lf 16175079625) (lf 16175079625)) (node (lf 2007251) (lf 8117423164328507850784) (lf 2007251) (lf 2007251))) (node (node (lf 1319057) (lf 1008905281637974068) (lf 1319057) (lf 1319057)) (node (lf 9002857885867424759956) (lf 8486511179185817124916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 140754334187576) (lf 1794139) (lf 1794139)) (node (lf 7852630109) (lf 1153030368606601272) (lf 7852630109) (lf 7852630109))) (node (node (lf 14564139161) (lf 1008923973335646294) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 8855446063959214129210) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17248821469) (lf 140750105313292) (lf 17248821469) (lf 17248821469)) (lf 3178785)) (node (node (lf 1335331) (lf 1080963976731164726) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 8486529217773582450784) (lf 127007486173379) (lf 127007486173379)) (node (lf 892971) (lf 7010483406417541988374) (lf 892971) (lf 892971)) (lf 3227993))) (node (node (node (lf 1384583) (lf 119857371365381) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 1080981565829988398) (lf 34637770711055) (lf 34637770711055)) (node (lf 51133264076821) (lf 1022435873407041568) (lf 51133264076821) (lf 51133264076821)) (node (lf 958517) (lf 1153029267752779812) (lf 958517) (lf 958517))) (node (node (lf 7748434236364146507923) (lf 981884783251111990) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 9371873831031705026614) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869909) (lf 1022435875420307518) (lf 6241869909) (lf 6241869909)) (node (lf 17114783935) (lf 1153042463503122492) (lf 17114783935) (lf 17114783935))) (node (node (lf 120409073901723) (lf 1026943869269082208) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341879) (lf 8265123242996786741326) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076773038304280644) (lf 7010483402019495477262) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440943)) (node (node (lf 125906229436579) (lf 1035941174596911182) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646791) (lf 124806381305868) (lf 1646791) (lf 1646791)) (node (lf 1126030763894587562) (lf 1153040261929697302) (lf 1126030763894587562) (lf 1126030763894587562)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 1144037461258649696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663173) (lf 140752723230734) (lf 1663173) (lf 1663173)) (node (lf 17114718415) (lf 7010510433512864399392) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476787339) (lf 9060384814) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 7600896326860307644468) (lf 12282388627) (lf 12282388627)) (node (lf 14564384967) (lf 1022420480646676518) (lf 14564384967) (lf 14564384967)) (node (lf 17114783927) (lf 6936804530807277813808) (lf 17114783927) (lf 17114783927))) (node (node (lf 118208171532435) (lf 1035930177802911802) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639465) (lf 9371972910223507357750) (lf 3825639465) (lf 3825639465)) (node (lf 17114554527) (lf 720654007852449804) (lf 17114554527) (lf 17114554527)) (lf 3293449)) (node (node (lf 105014166282395) (lf 102265185058862) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228259873) (lf 1035951066443415636) (lf 4228259873) (lf 4228259873)) (node (lf 131407143297191) (lf 6493929535256949604372) (lf 131407143297191) (lf 131407143297191)) (lf 3522875))) (node (node (node (lf 172037) (lf 3473789) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 1008906378532012078) (lf 11879653541) (lf 11879653541)) (node (lf 1695945) (lf 1022407285433204758) (lf 1695945) (lf 1695945)) (node (lf 958547) (lf 8560118000500578123808) (lf 958547) (lf 958547))) (node (node (lf 927828394321764486) (lf 819754097153851444) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 101716973740181) (lf 1080962874132299828) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287332425) (lf 1044959919931719728) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248886969) (lf 8560172052492199690288) (lf 17248886969) (lf 17248886969))) (node (node (lf 3825475609) (lf 123154228576340) (lf 3825475609) (lf 3825475609)) (node (lf 11584834534455803985946) (lf 8265105217603160948794) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 193520556769312) (lf 792723697592205324) (lf 193520556769312) (lf 193520556769312)) (lf 3326229)) (node (node (lf 12819095695) (lf 1008905283181477940) (lf 12819095695) (lf 12819095695)) (node (lf 1613893) (lf 9371972927815693402198) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 1153024868632461332) (lf 16175145191) (lf 16175145191)) (lf 3293511))) (node (node (node (lf 204805) (lf 98966650789940) (lf 204805) (lf 204805)) (node (lf 11879669925) (lf 1008919572671741998) (lf 11879669925) (lf 11879669925)) (node (lf 5839167571) (lf 1022407286104293408) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 6789149506826970382372) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 1035926879268028468) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930803) (lf 9372026952319524274228) (lf 34638441930803) (lf 34638441930803)) (node (lf 12765561280206010400794) (lf 882808887701962812) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 208914457788476) (lf 7231979464182001549372) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 1270064574753816586) (lf 1080981567373705302) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 499771) (lf 9371972912422530613306) (lf 499771) (lf 499771)) (node (lf 141302345441441) (lf 140750776483852) (lf 141302345441441) (lf 141302345441441)) (lf 3178789)) (node (node (lf 12013838499) (lf 963872585442574394) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 9371981940512506298464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811051) (lf 6494001593950499291158) (lf 811051) (lf 811051)) (lf 3359067))) (node (node (node (lf 1384581) (lf 125354929872996) (lf 1384581) (lf 1384581)) (node (lf 7583703081) (lf 1035947767908483118) (lf 7583703081) (lf 7583703081)) (node (lf 64327135043605) (lf 140754333990944) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007269) (lf 1153018272770555942) (lf 2007269) (lf 2007269))) (node (node (lf 83418980840614172431630340) (lf 1026920779524898870) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 1080963973643927606) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843421) (lf 1022435875822960708) (lf 1843421) (lf 1843421)) (node (lf 17248952545) (lf 8117540274411494113342) (lf 17248952545) (lf 17248952545))) (node (node (lf 14832378011) (lf 1080987064931844192) (lf 14832378011) (lf 14832378011)) (node (lf 69823216705583) (lf 8412724217184495861838) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705812644005) (lf 1153012773601722382) (lf 134705812644005) (lf 134705812644005)) (lf 3375413)) (node (node (lf 8412526037914533249156) (lf 123155906297940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 124807723646988) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 7010483408616565243930) (lf 1957999) (lf 1957999)) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 1080990365010231398) (lf 3825541159) (lf 3825541159)) (node (lf 1695823) (lf 1022408384810631188) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992432) (lf 6936768493214165762080) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 909820593553129611) (lf 117656804573230) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1482805) (lf 8264979113515059462196) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1022435873809694758) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249001689) (lf 1153022671488221232) (lf 17249001689) (lf 17249001689))) (node (node (lf 7895918115861830975622) (lf 1144016568860000314) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974297) (lf 8043708259921224646714) (lf 101717107974297) (lf 101717107974297)) (node (lf 17114456223) (lf 720657306387382284) (lf 17114456223) (lf 17114456223)) (lf 3244301)) (node (node (lf 10805829783) (lf 119857371365422) (lf 10805829783) (lf 10805829783)) (node (lf 3825606689) (lf 1080989262411497556) (lf 3825606689) (lf 3825606689)) (node (lf 9076843046387410583718) (lf 6493974571253223391252) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522881))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 15637815465) (lf 927843783054671918) (lf 15637815465) (lf 15637815465)) (node (lf 16174932169) (lf 1022420479572934678) (lf 16174932169) (lf 16174932169)) (node (lf 974899) (lf 7305757417884556427296) (lf 974899) (lf 974899))) (node (node (lf 3288473615) (lf 927840488210939956) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447589) (lf 8412679166894570913844) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691792317210438467608) (lf 846777891659677752) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153056760913526968) (lf 1153040263674527792) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10805780631) (lf 125353386082388) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559963) (lf 9371909862027747311674) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843417) (lf 828759092217905164) (lf 1843417) (lf 1843417)) (lf 3277079)) (node (node (lf 6509830161) (lf 837769596852715574) (lf 6509830161) (lf 6509830161)) (node (lf 15369543875) (lf 8486511200076538052698) (lf 15369543875) (lf 15369543875)) (node (lf 15638241481) (lf 1153040261795479572) (lf 15638241481) (lf 15638241481)) (lf 3457359))) (node (node (node (lf 598033) (lf 102265185673274) (lf 598033) (lf 598033)) (node (lf 103365905563812) (lf 119852807913518) (lf 103365905563812) (lf 103365905563812)) (node (lf 14430134467) (lf 1022418281220735008) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 6936768495413189017636) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 1144013270325116980) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 8264979114614571089974) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853147) (lf 1022435875286089788) (lf 14832853147) (lf 14832853147)) (node (lf 1720444884563640382) (lf 8560145037491505184828) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14698143899) (lf 1026940570734198874) (lf 14698143899) (lf 14698143899)) (node (lf 12685107381) (lf 963883575726997582) (lf 12685107381) (lf 12685107381)) (node (lf 811075) (lf 140753058463756) (lf 811075) (lf 811075)) (lf 3309861)) (node (node (lf 8338730055520019054755) (lf 1035930179480633402) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 138001326563388) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 6936768487716607623190) (lf 2056431) (lf 2056431)) (lf 3490139))) (node (node (node (lf 1646737) (lf 139648581017726) (lf 1646737) (lf 1646737)) (node (lf 16174686353) (lf 1035951066443415598) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 846766896543399972) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 8560118003799113007142) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147957909) (lf 1080963975187660854) (lf 12147957909) (lf 12147957909)) (node (lf 100617327796375) (lf 9371909859828724056118) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101288607) (lf 140754334285892) (lf 15101288607) (lf 15101288607)) (node (lf 3227907) (lf 1153030369411907652) (lf 3227907) (lf 3227907))) (node (node (lf 12684894357) (lf 1035953267681312868) (lf 12684894357) (lf 12684894357)) (node (lf 140200551866527) (lf 8855464089352839921742) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099005867797004452) (lf 1153018271159943182) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3424567)) (node (node (lf 30239724199971) (lf 139648580960340) (lf 30239724199971) (lf 30239724199971)) (node (lf 15638143177) (lf 17181728780) (lf 15638143177) (lf 15638143177)) (node (lf 7584210991) (lf 7010609509406131847194) (lf 7584210991) (lf 7584210991)) (lf 3539303))))) (node (node (node (node (node (lf 548871) (lf 3309929) (lf 548871) (lf 548871)) (node (lf 88859811120685952352403462) (lf 1026940572411920474) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 1022408384407977998) (lf 1663171) (lf 1663171)) (node (lf 8523735087) (lf 1153049058291286042) (lf 8523735087) (lf 8523735087))) (node (node (lf 1138699) (lf 100064484048942) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 1080990361923141678) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713788998) (lf 1022438072698765348) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986667575) (lf 7231979452087373643814) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 102263641767994) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 9371927874227233570870) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101190303) (lf 990910671921840216) (lf 15101190303) (lf 15101190303)) (node (lf 3514795) (lf 1153040265150922822) (lf 3514795) (lf 3514795))) (node (node (lf 120957017735316) (lf 1080990363466727526) (lf 120957017735316) (lf 120957017735316)) (node (lf 139650796044446) (lf 1080981565829988436) (lf 139650796044446) (lf 139650796044446)) (node (lf 108203214782563847118798886) (lf 1153025967741452302) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277113))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 98961684070446) (lf 3825606697) (lf 3825606697)) (node (lf 1695943) (lf 1022424877485293588) (lf 1695943) (lf 1695943)) (node (lf 17248952553) (lf 8117360113933724549152) (lf 17248952553) (lf 17248952553))) (node (node (lf 1171471) (lf 125353251864622) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 8043708256622689763380) (lf 33538661720085) (lf 33538661720085)) (node (lf 16577650839) (lf 846773493613166640) (lf 16577650839) (lf 16577650839)) (node (lf 17248985321) (lf 8117414165925346115632) (lf 17248985321) (lf 17248985321))) (node (node (lf 1677910037) (lf 981897977524863054) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 981886979388637242) (lf 12416622745) (lf 12416622745)) (node (lf 1144037465017401502) (lf 140747554865164) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 3244303)) (node (node (lf 105014032031895) (lf 139648580960302) (lf 105014032031895) (lf 105014032031895)) (node (lf 4765294659) (lf 8265123247394833252438) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243881) (lf 1153011674492731412) (lf 62129454243881) (lf 62129454243881)) (lf 3260741))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 3959775267) (lf 1026922976333217838) (lf 3959775267) (lf 3959775267)) (node (lf 1974497) (lf 140752723296278) (lf 1974497) (lf 1974497)) (node (lf 2023669) (lf 7231979448788838760480) (lf 2023669) (lf 2023669))) (node (node (lf 11879456911) (lf 981883683739484212) (lf 11879456911) (lf 11879456911)) (node (lf 103915996881045) (lf 8486484157588052852788) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272265) (lf 1022438074040942648) (lf 15101272265) (lf 15101272265)) (node (lf 2089211) (lf 1153024871048380472) (lf 2089211) (lf 2089211))) (node (node (lf 14563877013) (lf 139646903238740) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 9371927876426256826426) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821409) (lf 140749299908620) (lf 17248821409) (lf 17248821409)) (lf 3244315)) (node (node (lf 15100813465) (lf 1008906382693105718) (lf 15100813465) (lf 15100813465)) (node (lf 56630687948871) (lf 9371972930014716657754) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 6493974572352735019030) (lf 909421) (lf 909421)) (lf 3473751))) (node (node (node (lf 1106053) (lf 10603888647) (lf 1106053) (lf 1106053)) (node (lf 34637904994343) (lf 139646433132590) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132995624981) (lf 1130507970812559392) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 8117414159328276348964) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 927841587856785462) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091763) (lf 8265069186607118663734) (lf 105015777091763) (lf 105015777091763)) (node (lf 1810525) (lf 140752723607612) (lf 1810525) (lf 1810525)) (node (lf 17249067247) (lf 8117540273311982485564) (lf 17249067247) (lf 17249067247))) (node (node (lf 14698373275) (lf 1080983766396960858) (lf 14698373275) (lf 14698373275)) (node (lf 4228341807) (lf 8265105228598277226574) (lf 4228341807) (lf 4228341807)) (node (lf 1859747) (lf 1153006176531857422) (lf 1859747) (lf 1859747)) (lf 3309863)) (node (node (lf 10773348927599102173188) (lf 981897979068366926) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 7047028805) (lf 124805307432972) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 1153024868766679062) (lf 2056395) (lf 2056395)) (lf 3440993)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 1035920284480454790) (lf 1026943870946803808) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197963) (lf 1022424877082640398) (lf 13893197963) (lf 13893197963)) (node (lf 16175194319) (lf 1153011675298037792) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 113258623778862) (lf 5033271307) (lf 5033271307)) (node (lf 12148170899) (lf 8412535051706494795828) (lf 12148170899) (lf 12148170899)) (node (lf 14564384979) (lf 1022413883576811558) (lf 14564384979) (lf 14564384979)) (node (lf 2023607) (lf 1153040263003439142) (lf 2023607) (lf 2023607))) (node (node (lf 118208171548823) (lf 1008908580172857402) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 9371954895824997842998) (lf 1515577) (lf 1515577)) (node (lf 14698602655) (lf 140754334482524) (lf 14698602655) (lf 14698602655)) (node (lf 3211529) (lf 1153049062452035672) (lf 3211529) (lf 3211529))) (node (node (lf 120958896832660) (lf 1144046255808168048) (lf 120958896832660) (lf 120958896832660)) (node (lf 4228358177) (lf 1080983764853276756) (lf 4228358177) (lf 4228358177)) (node (lf 135805324288199) (lf 1153042460416114702) (lf 135805324288199) (lf 135805324288199)) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 837769590141796398) (lf 11879653543) (lf 11879653543)) (node (lf 1695887) (lf 140752723279892) (lf 1695887) (lf 1695887)) (node (lf 1153054011731804336) (lf 7010591498306157215776) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 711647915559436422) (lf 131950455947310) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025196665124454420) (lf 981883680853753908) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348821) (lf 1022424879364341808) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580601) (lf 8117423173124600873008) (lf 16443580601) (lf 16443580601))) (node (node (lf 2214797333) (lf 117656804573268) (lf 2214797333) (lf 2214797333)) (node (lf 33539064487963) (lf 1080966172667183162) (lf 33539064487963) (lf 33539064487963)) (node (lf 193520556802136) (lf 846764694902669324) (lf 193520556802136) (lf 193520556802136)) (lf 3227925)) (node (node (lf 105014031999119) (lf 98966650388532) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161600707) (lf 8855446079352376918102) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960214593576) (lf 7010555462912068419604) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3211591))) (node (node (node (lf 1368199) (lf 10603577351) (lf 1368199) (lf 1368199)) (node (lf 1400971) (lf 113255335444526) (lf 1400971) (lf 1400971)) (node (lf 16175079569) (lf 1022424877887946778) (lf 16175079569) (lf 16175079569)) (node (lf 2007219) (lf 8560145022098342395936) (lf 2007219) (lf 2007219))) (node (node (lf 1450129) (lf 1026919680013271092) (lf 1450129) (lf 1450129)) (node (lf 9002839869819446395028) (lf 8855446060660679245876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558296054712647754) (lf 855787289937690684) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 208914994790492) (lf 8117540271112959230008) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 7969822190145161576596) (lf 1026938371845161046) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227823600260169882) (lf 9371954898024021098554) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 140750239547404) (lf 15101304993) (lf 15101304993)) (lf 3211553)) (node (node (lf 2617548835) (lf 1144014371514466358) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 8855464099248444571744) (lf 127008023044291) (lf 127008023044291)) (node (lf 909411) (lf 7969714098252183502870) (lf 909411) (lf 909411)) (lf 3277145))) (node (node (node (lf 1646727) (lf 119857371734106) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 1144031961552699438) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972254741) (lf 1022438072430329888) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 6789194543922755797030) (lf 7852564565) (lf 7852564565))) (node (node (lf 1220629) (lf 981884783385329718) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 981884780365381686) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321749) (lf 140752723623998) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106302) (lf 1153049060572987452) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8043618172539877081226) (lf 1026943869403299936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341871) (lf 8486484171881704013902) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280612) (lf 7969714093854136991758) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457327)) (node (node (lf 12148088997) (lf 1080977170870698062) (lf 12148088997) (lf 12148088997)) (node (lf 14564270279) (lf 124806918242316) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 1153042460952985622) (lf 7584194661) (lf 7584194661)) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 1035953269224816740) (lf 1384489) (lf 1384489)) (node (lf 1810635) (lf 140754333843470) (lf 1810635) (lf 1810635)) (node (lf 1144046262788341966) (lf 7969741125347505913888) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 13624270987) (lf 117653515911173) (lf 13624270987) (lf 13624270987)) (node (lf 12550824099) (lf 837768492375031860) (lf 12550824099) (lf 12550824099)) (node (lf 16577667287) (lf 1022421580158320678) (lf 16577667287) (lf 16577667287)) (node (lf 16577781975) (lf 7010591507102250238000) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145171) (lf 1035930177937129530) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639449) (lf 9371981917422762115126) (lf 3825639449) (lf 3825639449)) (node (lf 17114521807) (lf 792711602964119564) (lf 17114521807) (lf 17114521807)) (lf 3326217)) (node (node (lf 10805829787) (lf 113260301500462) (lf 10805829787) (lf 10805829787)) (node (lf 4094107697) (lf 1080987063388209236) (lf 4094107697) (lf 4094107697)) (node (lf 135805189808295) (lf 6789077440436839301140) (lf 135805189808295) (lf 135805189808295)) (lf 3350935))) (node (node (node (lf 303109) (lf 3506557) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 1026920777309929518) (lf 12416524453) (lf 12416524453)) (node (lf 1843407) (lf 1022408384944848918) (lf 1843407) (lf 1843407)) (node (lf 958515) (lf 1153022670414479392) (lf 958515) (lf 958515))) (node (node (lf 1187857) (lf 819754097288069172) (lf 1187857) (lf 1187857)) (node (lf 103915996995749) (lf 1144013269855010868) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332287332377) (lf 140749300326448) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248755897) (lf 1153029268558086192) (lf 17248755897) (lf 17248755897))) (node (node (lf 5972959257) (lf 123154362794068) (lf 5972959257) (lf 5972959257)) (node (lf 11584825526706189451290) (lf 8412679170193105797178) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1585320401323098144) (lf 140748494503948) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3162391)) (node (node (lf 7010483411371519295630) (lf 1026919681690992692) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11953868501719538221060) (lf 9371981935014948159574) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132506789404841) (lf 1153025968144105492) (lf 132506789404841) (lf 132506789404841)) (lf 3342663))) (node (node (node (lf 335877) (lf 98966650806324) (lf 335877) (lf 335877)) (node (lf 12685025451) (lf 1035941170838618158) (lf 12685025451) (lf 12685025451)) (node (lf 6107603027) (lf 1022408385615937568) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 7010510435711887654948) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 1035926879402246196) (lf 5570207763) (lf 5570207763)) (node (lf 34638441930791) (lf 7600896327959819272246) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558295504352788506) (lf 1022424880169648188) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1711431637323710524) (lf 7305766440476973973564) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10671579283) (lf 1144031962157006934) (lf 10671579283) (lf 10671579283)) (node (lf 4094124085) (lf 8855473085556978401338) (lf 4094124085) (lf 4094124085)) (node (lf 17248821409) (lf 140751984590860) (lf 17248821409) (lf 17248821409)) (lf 3195173)) (node (node (lf 11476983971) (lf 981886983952089146) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 9372026976508780085344) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 7305658333195195957270) (lf 614443) (lf 614443)) (lf 3391835))) (node (node (node (lf 1646725) (lf 126454441500774) (lf 1646725) (lf 1646725)) (node (lf 7583703057) (lf 1080983764853276718) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400632900) (lf 1022408385884373028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007221) (lf 6936804525309719674918) (lf 2007221) (lf 2007221))) (node (node (lf 10182981059645284720644) (lf 1035927978779656246) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 135802102669463) (lf 1144014369366638646) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101288663) (lf 1022438074846249028) (lf 15101288663) (lf 15101288663)) (node (lf 141304291786976) (lf 1153040264614051902) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 12684845205) (lf 1144037459580928096) (lf 12684845205) (lf 12684845205)) (node (lf 69823216672815) (lf 8486511193479468286030) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108474179749) (lf 6936768483318561112078) (lf 128108474179749) (lf 128108474179749)) (lf 3424565)) (node (node (lf 1368103) (lf 125354929586260) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 124807857881100) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 1153009475872096282) (lf 7584211047) (lf 7584211047)) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 1144040759793533030) (lf 7046766631) (lf 7046766631)) (node (lf 1504262753983479878) (lf 1022418280415428628) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 1657386792662171696) (lf 7010555469509138186272) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1206973497100812292) (lf 119855693643822) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 29140480991253) (lf 8412553066105004310580) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415255) (lf 1044959919260631078) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249001657) (lf 7010609521500759752752) (lf 17249001657) (lf 17249001657))) (node (node (lf 7896026202252887867526) (lf 1144016568994218042) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 8265069188806141919290) (lf 12416639157) (lf 12416639157)) (node (lf 1144037465285902542) (lf 792714901499052044) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3260685)) (node (node (lf 105014166282383) (lf 123155906297902) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441185969646010416) (lf 1144039658134208596) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9076870067985174806694) (lf 6789122476433113088020) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 15637881001) (lf 102260219002926) (lf 15637881001) (lf 15637881001)) (node (lf 15101190289) (lf 1022421579084578838) (lf 15101190289) (lf 15101190289)) (node (lf 811091) (lf 7969840204539308245024) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 98964972666932) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447573) (lf 8855401024664405458996) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691792317210304249880) (lf 1022420481854636088) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1153056760913395896) (lf 1153042462697816112) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 12416393367) (lf 126452763508820) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648923) (lf 8265123232001670463546) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248821465) (lf 846773490995822604) (lf 17248821465) (lf 17248821465)) (lf 3293463)) (node (node (lf 1297089471455625232) (lf 927841589400289334) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15369576645) (lf 8855446081551400173658) (lf 15369576645) (lf 15369576645)) (node (lf 15638241449) (lf 1153042460818767892) (lf 15638241449) (lf 15638241449)) (lf 3490127))) (node (node (node (lf 335897) (lf 102265185058823) (lf 335897) (lf 335897)) (node (lf 11812552868) (lf 123151745450030) (lf 11812552868) (lf 11812552868)) (node (lf 14430134419) (lf 846764697520144416) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 8560081973902582349860) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 1144013270459334708) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 8412553067204515938358) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569931) (lf 990895278759051324) (lf 14698569931) (lf 14698569931)) (node (lf 210015244697662) (lf 1153025970828460092) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 12550627475) (lf 1026940570868416602) (lf 12550627475) (lf 12550627475)) (node (lf 1548475) (lf 981897974504915022) (lf 1548475) (lf 1548475)) (node (lf 811043) (lf 1153002877996924942) (lf 811043) (lf 811043)) (lf 3162407)) (node (node (lf 1351717) (lf 1080966175754420282) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 124804099325964) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 7010555464011580047382) (lf 1958091) (lf 1958091)) (lf 3539291))) (node (node (node (lf 1384601) (lf 139648581034110) (lf 1384601) (lf 1384601)) (node (lf 131953274978448) (lf 1080987063388209198) (lf 131953274978448) (lf 131953274978448)) (node (lf 48934106587207) (lf 1022420480512458788) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800663) (lf 1153022670817132582) (lf 8523800663) (lf 8523800663))) (node (node (lf 810731505810817156) (lf 1144014369836744758) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642742935) (lf 8265123229802647207990) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101255887) (lf 1022435875957178438) (lf 15101255887) (lf 15101255887)) (node (lf 3260675) (lf 1153040265016705092) (lf 3260675) (lf 3260675))) (node (node (lf 14832378005) (lf 1080989263820882020) (lf 14832378005) (lf 14832378005)) (node (lf 140200551833759) (lf 9371972923417646891086) (lf 140200551833759) (lf 140200551833759)) (node (lf 1099004218327990436) (lf 1153022669206519822) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3473719)) (node (node (lf 56628540203047) (lf 1008923974879150166) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 17181925388) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 8117414153830718210074) (lf 8523735143) (lf 8523735143)) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p33170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5a5ffc1e70ca21b2c324895d19d22ffc35f8ccd02960e6463a4bff864e16ec54fc35906aa2a7a4aec6510c921aec0a686bc83cf194432481e70d7e2ffc4ae814b18e925765ff86490ca2079c35e85c10b86416463a895d0302343a5ffc6490ca2079c35e8bff1999417638d882b0e712ffe315839d197525763648bff0d9213b4225895c97ff2ffc2758b8c92bb257c4ae808498633dc438747578c5632ea0f3c1e70d7234342da90590eae417463a8c310302343c82f84eb17fd417e3648b8c9863417c687846d02fa30c282ecd0d0d92417482f8d0f0a5a13b42238bbaa0bf060c618846f083233f282eccbb06a21b1c365905d09ce2cac5cf8b9b072a3ce47fc47138e2603cc40787309f5b12fc0328fad0f9d41766868d0f0a5a2ffe2238b928eaf18ac0f3d0590d8e19442ee86490c3218bc35d823b019e0fe40a6905b1a26096c5ff8c8d0066089482e85af100220ac3ab81e703c60a740e7832919460bb47bf8cf106de229a82ec3e307ce341467e8051007e02123acc8250eb1416e4c089850109416632c85dd0c9216ec317825b0af9415e0648084a0ab09f40424f199e320e7a829c14d0109414609581390915413e78e866b0b961b3a826c45b075e0f4a825d02109ca17b42318461049e4126125802ea08f03340e5808108a141160ad8f2186be3c82821c299052e101a820c7950f3e1f7a81fc6c70d221844377503d848e078281dc0cb03951f1641387c48fdb12bc78647bf8fda1efa81cc14d0476033c04250378f3e1e527e0c77f0ff720643fd45d98bb23f043c84fbd86e63ef281ac3d10b3140ce41d878b20631b74817c63d066140b63f28530a0573d6c416502986ca3ef2813c459099d409641887e49f87156c7e150238cfa17fc36d50218bc6197c272501f878e16127f1c3f701093c563658f13069a3c5414b82991fc51d0e4148742a03b3eb40324f138d9617ac12882531e253f762fc8fdca03717e436d480d901a176280cc67f0dbd1c0e381882ea02f19a4385c70b105a1b42808c4070bd93f763eb90111fb940560ad9002a02709341af8260a0231f5436d870b0c6220b4367500f907a1f527eec4d309a217447ee500d8c0a1b82805c82f10621e6a3f5c6810dbd1f5e41d883f0e161c0c41687d720151c1e38387eaa017134c26885cb201318d4367500781c6048a7dfc6cb05223efa802c4af0915400e365829106f20d22800c69b02320c327ffc69b0619103e303868106ee1b72206c40f081a00ba7fec6cf1ff71dc47fcc67d0bfe1b722c4c55b0b113fde2b1861307a21a5c2cf4ff5880a3e1a7f9c233045a15f2405c7d51016133c31f85d89fe31764416883d10153fbe2b18567041d1f7638387dc9fdb3fa43678feb905a1c2c3ea883b1e893fa620086050c6218d436d8fe79eae133a7f2c8310fad3f8e2098411005d101e2058407005d3d5e7ab87d69fc30d7c1314fdf9f9221027eec63b0db53f6e2b28567005d3f6633f86da9faf05a40b5802e9fab18747e9c82f1062204a7e8cf1710213f3e2fc86dc9f9b15847c34fb38d36046418347719f6e20ea384c7090ee11c1637188410e0a1df441f87030f1a09141438fb306623f2e1cb82e28edb1db47e4c8270ff13f1e122826e9f8b0d7c1a34fc3878e16223e3c7fb10321f1a7d9c6e31f6609ba7e0c81910193efe1bc83469f7b0a1c1984fbb88aa121a7dcc7d51f6f20f44164fb590321dba7d9c76f1032210a7d8c0db01fd3ebe027820c9f5b203c3894fab852a199407383068b1b013c2c6820e9f5300f411681d103e93e9e027822f04193e963968fa390561d3a7d0c0e101be199202bc05b00ae022c04f4f9f85160d1a7cec11b0d3604727cdc289060d3e6624784970cc938d671a8e1b045638a271ac227045238d27cbc03b028a02127bdc59307e23dea7cac5630b2a17b27c9c677059910c602884309f23013c125820e9f1f39241f18e4e9f1b3e1c2f686c902dd3e2e117822d04b910c621883ad07a53e261f6842707b13e1e365824d0bd93e163098f83880a17b27bdc04f1ef53e0617683809c1308a41128e089eff013c11880849efb10242f64f7b842200b41eb4f7987da109c2284f7780a20fc40424f7586523dce33b82d09ee320ac3ab4f6d845a3db27b7c14903953db602781d104211eb641487ac8887110c0424f6b8e1620b436b4f69849a098a7b3c3fb01093d967b086d71ec720b4385878b10360cc42ea86449ec317242e6864506623d7e40f88270f1d3d7603c84ca9eb720f43c54f599e621b7279dcf3b0a5d3d5e381883e9e7320ec41f870b0e0620b43c686d30c6e3ce27aac3750c0e09143708f3106693d4e18883a09ea30a2c1684f4f895e14ba7a6c5610af53d2e39d88250e4d3d2634d86649e8f1b2420484e49e8b181420086db0c76133a7a1c67f0c0a1b6a7a0c6db1e7f1744267479d8e121e7279ec3f50d753cee78b87e29e731b5479bc5cd06613cd61de802e9e5b3cb4385882d1e521e34381883f1e671b7c37086310b8e1b42794c3330c6e3ca2798c83f1e5f20c43c64f2d8f1620ec199863d0dbd3cae14283309e530cd4793c5cd0da13c963ea87d70e161c0c416883f1e471b3c2e386da9e4309341a54f1f85220e2278ec45709da133a78dc3a907d619d41e04f198f323c5e41e883a9e2b1394331834c9e2713942308463005d) (ReplayFast.packedGroup 6 0x3b2a3fac073053a01d419487f490e71d0c0a947f58cda0d643fa88a7110e22a42f9836d1ff51fd61ac866d06de1fbc188835f1d8d1fbe47a88f70be63fea3c5c06700ea005c018820d074600fc83a807300e2079c3c587f50d121fba3fac073053a01d41948067002e083447f88b1130226241b5828306221564301868503fe395417185a10f02161c3cf87fc8f17019c03a8017006208341d18073053a0ca40f38fe10ede23fc1c188b113120dac73c476f8d1241ec1b183810a3614740d6806700ee00641eb8073053a01d4194876f110e22a444c888f06220f1c766476f86b219b401d876f0da6139c0c3476f905a1dbc41e88f7122a1e2c3bec24520511dbe419882d104e20f43be878b09c6238434281ff2105138e1228f2a874716d4345907880630a7401f90750d1e00c42718fe10746229c4888a9f212a1dba1d1c1b90be619b401e8359212a4264368882d105e20f4418878b0f360e8c138825f013e090c795891489c7079c34780310fea00fc83a898103ce00c434784e30feb01cc03887efa0f6068c3cac5450395138e1ac8fe10be619b4458891d048a0a141b3909680631a3c01f907503ce00c4453835909c626041b7876f1fc224423b7c607007e41d4122828506621e443ca88190f3e1dbc4238ff912f616d483c8651813e07dc138826e89c741ec1bf8872813f16d4305862e806319447f084e3212a17cc2ac866d007600c401e803f0c320d6484c8e0f1cda369c69b86d1025e02fc41a882f103220c43fa879b0ade16841f38e7b04e20e7c18a85ad1006201c41287e10e3a1c5404f800100c9138e0f386511fc21a3c271907b116224741ac83670fdd138e1b181e70ca23f841ac87ef06fe0d642f985590cda138c2d08d0c89c7424c306803b1cf6095c2f684e3082e061a3f7c5f30ab219b4458891d048a0a14198878b107a1fbc3ba882d0ae20abc36b8471128d19460f386511b813b5622c84d09b831a3c83d85f30cda0d647e28dc11daa16d44c488a9122a40ce1b786071f6f09147cac6d11de33edc8194ed586b200fc76a90951de13b5673d827120f600fc458891d06ce3e5412b8ed51db93bc677d856b1de11ef640c87bc9f8b0d64347907b0be619b46e08fc521333fec84ac36f06d2222a7e2c8b1123a0d9c8464ed58ad63b526e0c291049a3f12328c5f30cda0d8c6e085b50ca222a41ac8fe121322452328c07500ce005c6e085b5041e0d8c2f9866d00e200ec00983591ff63f84846837f015e424c32882430bd6095c84a818709ce1b5c416883d0f16426c6d88d5f1b5209a4426509b86b20a7c198885ca12b00fc0bd841a89c7005400984e302dd424e01d80150026063c0c284dd02dd42362f985590cda00fc48e908d11620914142833107fe1e2c41e882d0dae139c20d4dc1a12a15ac73d827106c617cc01d83590cda424c6e05099848a0a1484bc3310e171c2c3c550959cf609c41b185f3007600fc1ac866d1b72424e36882a5212320e43ce839e9f2b24744c488b1048a0a14198860b0b3241e47ca8791084a07dc40c892b0ede18241374ffb9ff61b42847c6250bd9423648e88b1048a0a1419886030bb13a2e74585831df9422e14d8664a0ff19dc83f4e7983fe0c4473c50899f82420a843c18108354216145835d05a1420e141831105c542067da87909ebf3d7c322507f807600f4144831f059d41f610c8c9ea0d7019483580a49fc300f41268fe0a0f718343774e7b807a18bc2f0825e9cab00f401f8e551cfa15ac73d50798c16166a3cccf5b0f311f563ea883d0fc614ba83ac56120e91fe63fc88270f7541de1488304a0eb19d42dd857a8ca300f483a41e78ca200f40f385e920eb18ac12f4f6b90321fd2405cf6b10151c46412871100c930c60328c3103c1418633485f30ab20b3c16681df06a234362b786d11a0b1fcc413883299e304fc04247c98f921cde41487368bbb05242ee481d90622074322465d89d63fb2328c1e720c2112c32886490cba1afc31585c3197634140428149064633c463a47138e26019267ec1bf19fa1cea678c6c70d960e0c1ca8cf09a0b343465d865b0ca20134025804f00a2312460b8ca31a0a12ac1348483113941ce3e5872d90561cb2838c4ed178141be1f284bea0db019404f906b92ba1c3a32ec62b0d7219740668ccd999a41ac65d465d8d7218ac2e18ccd19761974042814b20d70e7463a465d8096013c02686510cba0c246668cbb1892305c65182db04d22222834c0d302093e8e0a0811a8e373e8c38d444f889e0212833c84120cb209c3be50638ce2207e413881f0c891f3641287cc9a271d34391c8290e4533f64128750991b1fec3c847c78d06121c3e3858492bb20ac38d491782320c223abc14b0bbb032c04241e783ce41842ee862f0eae00f401f8d13191a15ac67e4757819e192432886bd047609c44ae80851efe177432c86510b36014433485f30c921af418786c70d961d5c48b898b06aa0da4805c39f17ff402c36847579a26328c2c18d0483cf418432c86510bba19240f38bff0eae16ec317857b0d7a15f411d80cf007e02143658ce920ab0d641aa81f311751d5e83085dd0eae415411d85c30c5d418632886490b82417e1fc86baa0ab079c2f4905504c141660668084a0ab2ffc0f386cb19d20d54489891120a91d5e0f386510c921af46748ccd072e)) (q (ReplayFast.packedGroup 6 0x3c7241ec0e3023520c62f986d68f771eec3e2848690573a3c2c18f0690530ea41eb4827812e1bfa412c03320d5208e364904a8e0b0dd4382409580960252410c56112a11f1e2ad87c68af715842bd481b8d06407a40cc0511f11205e2ad8da6901f011483445dd84761772406c68d11e1201601b903c8adb15642b640f1806a03c22c2c55b0b09078e01b81e283cb00dc0f241e1806e07821dcc03907710ede01c83b6877700e41dd40a38066028a050c0330141029601980a4820f01140834105808a0412085c0450215042602281088207011408140f5806a03d2054c043015102ae02180aa815b010c0564203808e080a102c047040908060238200840f011c10340f7806a03da079c03501e50f2e02483ca879301241e445878ab6161a3f8c8310fe11c5641e87148023203c00847a7901e1e9a3b2c80f0ec91d6e407875a8e3f203c38f4803901e2012394c80f0e511ece40787b28dfb209437e47b1904a200a3d2c8250f491d8e41287628e77209439d472f904a1cba3cfc8250f611e063cf87808ef31e7c3bc4809903220323f9c819102d1dde41387768f87209c3e147ab904e1fca3cbc7970f55201e3cb88088fa71e5c3e947b78f2e1eda3f0c7e1100d1dce3f087728ecf1f843b3475d8fc21d7237dc82b0df51e8e41587a28e8b20ac3a240979052025a3afc8290ebd191641186448e2f2084322471590361912032c71700c91c3e38a80648e1b1c3c03246ff8e1a0192008c6ff00211c0638080108dfb1bf400846fb8df600422b7c5590add15c62ac8570875b01441d64fa3809a3e8a3b7c6c70edd3fce363907a9fdf158c83c4fc580a24132790c6cb1e413ede36590449f3b01347ce458d845e16327d8c22d1f5d3e7e2b08ff29ef700ec7d84f51809a401a79ec6cb1f3d3cae1198f7a841f013c1074211809e084210ac04f04290f5e02883d687b701441ed43d580a20f521e9c05107a50f6602883d88ddf1b1c3774213809e084a1a7c6cb069d139636484e483bb159c0ee43b38aca0eca059c04b0165167e2b1859e823b013408e411f809a047a091c04d024504860268120816b012c05a40af809602ba058c04b016103fe01d80fe8237013408d457d8ac215f22cec5630b39166e2b1859a8b33158c2cc41f5807a07d21e0c03f07810d1e365834686931b2c1a4434b8d960d2a1a6c6cb069915fe2b0857e913300f444c4f1b8d924082781c04f1fdd1be601f8f1a812f1be40084095815e025404b85ec9d9b0194078872d0e1d3a2e1eb8565075e1992743c66501da39e2129c5e504a609443328e7b88ba117c0174e798bca178c736c09d1fb5395e7388e9505b6377272ace451d8e0e747554e0b9dc6160c7414da78bfe161a1d6c425075a0f5269bc64b0ca61aea686ce5d072a382a646c6750ac215f435e823711c925c633a85bb0d752586346860f0ac616d481a49518ace17940fa825e922b361c1348e8891470c8c45146c59d163c0a2bdc6751e7a15ea361c6c30c8e1b12488c141027e1afa478c4c5095523b632b864f11cb1aec35e88bd829a0ca2451c32101092266036801f03e920ee026804f061904363478323021a0c1a3f7c55b0c061a143f7482f8be619a4819480ba04a20ba3f7c1ff0b0d1e3641e883b1ff11e2e33485f30da10e8e2b183a28edf1a2483d40679cd236d41528ec6803300fc83a81e700323f843b786530ac61e2c033907b191a4254677406780ce01d47f7856306c60e0c1c0851b0a3a068c0d685150a121e3445388f512f607fc650478d91ca019c03a8fef0ac619a4650878d110e222c4548899113e22f4451478d901607fc48a897112c223b44a8478ba0fe23c43c5476f9fc200643298563007e41d40f3878d1a1a323483d876f03460e023c6c66d1fc200643298563007e41d40f383590f1a229c45485f3213222c483d837f10991e361ac8fe10032194c2b1803f20ea079c3c6907b0fde262448e8367211a26023f7c36f19dd1e3600c85e5007a3f841ac825f04e219b401f907500760d8c6178c8b054a0e7c3cd8831105e1e3436884e30be62442106c4011e3900c601e8262803300fc83a81e7006200647f086d900ce005c03a909511e241fc106838307463a243f788a7111622a42f9866906aa3fea3f7c7ef06aa24540ff88e08fdf181c3f7868103fe1b744bd883b0be6405a478d095119e220c45c85f30cd2181c1aa8fb68feb0d6c01d803d0cee3d423f7c8f50cd21fba00ccd3700ce01d400b87f5041a0e8c01f9075191a1a2483d83630702146c284851d035a14540d188e50032229c443888b1152227c44c88a30cd222f6143868508b213ac7b2401991ca019c03b801907ae01d400b820d101622f44bd891512c225c44a8866911db0a1c22c84eb118b1a1c7b248bd91ca07fc46288bc91cb00ec1a88184918b0d8474248bd918a22f41e38e8c901723d447b88ed11ca238447885f30cd2180c2008355048a13ac4054c8d80ce01d400b820d007a00fc47f88b1130226241c1891d06d61564301868503fe3a1c72b8355048a15ac8148c8d0b0d34de6d3868920f600ec01e8d3706fa21526e0c03b007a34dc45a4da7807600f446e8d378cee42123fac68f20fe1e2e46e907b06fe2152018c03f20ea019c00b8075006208341d1878b0fea343636c8073053a01d419483830cda0d6484a87ef0622) (ReplayFast.packedGroup 6 0xf4a8d3d1791c96018423e849d101e37328d2c0e90cc9468e01191a1819210ac059519981a603ca399c1d503e90b2639991951c1a45e4725916907ba319463391991c8e0f9c1ef8e4f1c921a848ce80ff05920aec1638665031612448cfc5490995467611c80291f420b248cdc57503e946668ca8e0d22f2392c8b483dd18ca319c8cc8e39058e03fc01583c10aee15e47c78fa10936132c21b90aaa3331ccc1a8841903151cce8ca8e0d22d2037407f8177058238e41cb8e2e8e43018402e806303c21d743998721232f45fc078519583be0f748b58e4f1f1e0f9c72383a923270f048c8c6750af9463e23e84caa31b0bdc1758664a3171d7439051878e3a02828b5d17922d6392a8bcd1791a6203246b680cf1c3e0f9472383e11c920ea41f48e4f07ba10ec1ea85810b2638548c381cf1c1a46162bb83c0a2f345e46e683e51c8e0f8472483a900a20fa4727916900c2018c1ee8fe3046608e411f823d1c2a38347178e1f039e0b6c69891851ada10ac1e983d508fa160410287670e7e04228c2c05d00c609a404491850401462606a80f2a30f017403182690112080c8c2c0a112ba1d828bcc3e11c920f741f28e470752109c25283d2a2d345e48b48e4b07ca391c1f08e4907520fa4727807907ba0f0421383d50b6211428c1c73923031cb40795179a2d2392c1f28e4707c239241d483e91c9e018402e806307ba0f0421b85690aee0f4c1ea8d311c1a11f42c085931c2a073c8bc8da3027605146e68e2f05b608143b0876712ba1cfc083917f801202828bcd1691c960f8472483e91c9e0f741f28e4707520f542c98e15039e0f4c23e84191c9a01842369179054a38bc09f8dcd22fb034c8bdc0f30e561cdc407517980c2018c0f2916f01ed45de10291758ebe1d528b7c75d0e6545a68b4916b22dd45ce16d81cf040945c61d488290b660f028b7c41d00ba3e3c2158d6d1a62458e0449162a2d313141ee916f1c8e0f9c1ef8e4f1c920f6403c85b522d211428b7d16f005a05046e681471b46034c0a68e2f00fe01841de91710e3a1cbc078829d054a07d470651719a620174052512f81e244bc082516f87ba13148558f8f028237340a38da301a60534717806100ba018c69883c10ad215dc70682a501e21cc438f875b0142002c0f2516d883a10646988e4707be39242158d6d011201748b1c0ab22c61c928b5c6b31ca145a62a88e50a2cf03640aa81050e761d1a8b2c73922c7257405050319e2e3d6c81851618cc2194c184515f8c7219048aec6dd22b73cc41985159849a41ac1af828b052e455e130826322ab08d40fa4fd59faa1b3a8a9c28306220aaa8a8c68f0609453e33584ef0da545360658f6ea29704a48a280d90e4e1cec0824fe3807e3f8a8a4c5c70db93d7e7af84e2a28f03640815145812202aa8a1c46d01e545061778120a27f1c3c3f085ae90530fac414513d839e078289dc66d15893ff63348ffca2730bb48685137849a0d2a89ac45508f144ce09e8120a26303c4897c72d0e7144b63bb82aca2570a0c8725115844a4072889c29106f6444c88a512986920d2c32b85e10ddd449e148837b0691449614283530665448e03c827ea243407489047c98f9212ea890c7cf097544063479100a23f038c08e4f3f8c763cfa172c31105060b9288ec31f2211446e126835f068d44664228837222f1b8436f85c70c621b3a88ac69506f61bba889c5e1069d44461aa8f28a21f0e0437750b3895a42ca880c67722014436309869707a21662885c35709c544261448f92a20f20dc882c66b0da5440e149820ea2030c7c35f50ff8b9a1b5a87ec289063e0b2a87dc45709a143e60f982d0a1ef0d7479e50e386ba438a7a9c3591ea543d61af824d1f0e19841a650f3846a09fa211c4010c12108a19fc33f0cc9103620685eca08b19e482250f18d9e1dc436f50ef8cf23d32857c675215d43b6345859ea1d70a0c33690e4a1d304ec08d50e783e615f27e0cfc105c543962ad8685103d438e1458348a1c316842cd50df8cda1b4a86ec7151059436e0ff8e88a00b115480250d98bd6098286bc287066543560a08120a1a7101429050d18462084a867c28b059941ae1af906aa19b04f408d50cb83e615fa864c1671e29431e0b390c5881213cc27250c385161992860c66b095e1b4c4058530a17f20fc38186cea17b17cc33486cea177093479e50b588ae42d2857c68b215d42e63368f259e4a133c2e585d10d9e1dc436d50b58cd613b48198f25099e20fc85a50b78fca1f8c3818f171e453d0678b8f40a16b174436d50b38b421aea857c5b30b3a3e7e7cf90af1f5d42c63b886d0a15f07442be50ad850a0d5c85450ab87520f4a7c4cf89106d42a636890a7a0560cca2dcc6910b721aec308869107de0ff42cc50a584663eba851c145065142860ec8faea13f038c7ce509d8d76426e33b8328a1330edc3cb8064a12f16f42bd43bf877e3d32849c81d107d423604980aea10b038c83dc13f023541e611f85c4a0d709341a6502d89d612bc819902ca0d30d741a6504f84760ca2826c4870f8a1f62825c21f0e2141160f982caa07b37a42418ef6a06b3ee436b50339fca1c0c82750258df61c92810c107203f1cdc37f5017812602c2803cfb90da502d606480b49f131c1c2974f4f89de3d3a747c23d0b89369e22b89518802133a478c82d201e))) (q (q (ReplayFast.packedGroup 6 0xa8c1528c7ea513089410f8c76a50f00e401b8c809863073c6185283a5061c32942c7110e1a1c748cbc72d232d4a0e39680f6a50300d401c8c26a4ff0b0493c526d80a217942b1856507da0f5c1318261007a08dc067924f24da021292ec3ef24b949f63159078a4f702e480e471b817e022c050871b037d49e62b08567249149de7ad8774a4eb10ac1ea52738ad631a2938c129020949be0248045188549b609f926b8ca6197c2b185650956109c1ea52698ac2159c11c81f4a4cf33ec2378d0aa4cb31a42378c6ca4c715842b283c0a4c301c403d80cf1041497e2b0856320f23a3c923525ba4b6315a92ec5630aca12541eb525b8b0631aa92ccf2f06614226342836b0fde07fc84452578b46344292acc89185a0a94664525387e60f02928c5610ac62e7c5d285a31745331e0cc8306996b33241ce8cb4996731ec2b58cc298df31bc663839d1965493e0a68085249b08ec11b825ea497194c33085630ace01fc0a6820f0611417e329864b07f6417a924c23703e9491e6398ccb073a32e2922c22f041d490e11f8328a47f15842b1923d810201fc2e2523b87f618ac91ac0cf08a1439e0b28161005d234633c90e68f930ca416987c9020d12a602284a91ac523067a68fa88b2b050424e811e895312a433b80471aea16541798d7f095201246c58f7b1abe23046c686f90cea1ab46c48fa911a23642460cf7b1abe011c6ba859505e635fc25488c108de48d46c448c1808e35d446082a51ae619d47d452358952012437c8d8a8b2b01246c584a50b293cae33b8f7a92770ea41e045958952011c6ba80491b163cac6c8923b1b1a24ec0408083023e00a406d8595042124ee91d8d8d0092362c0238d751e56364449d923f023d24ee25480491b1600ac01480db07ae16566af80491b16011c6ba85950c8e19dc37c8675246a36246b9846f0ad624ea91dc0491b16011c6ba8f2b1b2212a40a0811f01b619dc37c86b10cea357c6c48d7f1f5223466b982a50ad62342254c0471aea01246c58c17182a12a40a0849d07de48ec08f802b23a2165c1eb523b809a0c0417e82f30d7a164c74544a9895235c40238d750092362c91d9237008e35d40248d8b182e305491e802b0052039410884a301060f5a91ec13d008e35d40248d8b182e305408f811b0946066c0ec8d87042208bc1188d7d072235fa91dc047247a35d2254c0491b16305c60a9243094648ec0248d8b008e48dc6ba44a3894612a43325243808e35d492180491b160bf40ec92370421490e1178231248335f41ce8d7ea477011c6ba80491b1648f4795923b247f04fc361523d86020bcc35f523b823e3cac01486c3247308c410852378b26165c35d4f7b82763dea91ac1f51f5208e42cd4347852e09441a350a58b3e42942cc5233877a15fa918c69f0d56199278ac16709e63c5226bc45909ad48be34086dca45b00a40fa522b8e521d22914c68f060d3c9633f84591e49489e26b87dd108a3d0a912d0b10db5487e22c921e9e4b13ac792481b8ab6206a911c13d0239488633184d909c23c4c1a7521f89d64876367921b9f7225423eac7d512a1486614186870e29485e0148faea42b04fc0904f858ac63e12909c6dd0ba60cc238bc8090e2d48462d986c0a41f0f1c7a18843241b1ef420f520b89d625443ee88370da948261e387c68f331e641cf52078d8e1a54902c2890cc9480e2d082710c39480634c8664a3ff07447d751fd8cae0b2a8fdc1f304b91fc63f88812a3f3052c8fbc0cd039547d678b86dca3e70a3c07d82cca3e3099413081e9049e00ba8f7c68f063e3e6a8f6c66d06ae1b428f5c15b20d547a62c18f10a3cf051c26551e582ce478e22d90c4a3c313bc8efc66b0d9d47768ec8141023a3e8c24982fb0d41476e2e180190109476607280e70d431ab43508664a3af09b410051d5854a07828e9c11f23a3039c0728664a39f03148e6c199015d472e0a0849d0239472687685c4a38f0a341498328a38b0a5c128834ca3870f7c1d380f323460eda8e0c2df0b0608128dfc737020546f605f8033008a034c38946218c4217b28ddc2c101fd1d063db8740a37311bc1d383b6a36f1c3c3b98278a36b0dbc1b3836b15c515e62bc8754a13b0fec1fc808301024272787c3f91d7920ae4158f0ea36709fc8d8c08300fe132a891c07f2245003e081800f040146be1a98152a35b09fc11d823d0d8546ae11d827ea34f0fc41ec51a38f2e1cd28cac0a10e321c8c0545193810601ec22851798b460ee28b6c23504c545ae0c082609fab17c47ea516987c61c428a8c0cf08a23e3e041827e9c9317c433683590da1391e14491508617088c01b804502564072181c30b0cae0c0a212c13301a6120c08342c98592387c06782c91c3e0f747c78e4707ce0f7c7278e490c5645a4228842522da106a8b4d1790a7a392a7c7c03f0592387c8b483dd08323e3c11e8085009e38541ee91791c9601346e68e4d22d214f4265868d0d720c2c71782db11d2013c026830f05b60c2c27788f29f1f00fc1648e1f22d20f747c780510752021411a91929c1b1fec38b42c9859234c22bcc75f0405126e3978726859345e4725916907ba319463391951c1a00f41648da322d6393c7c783e700a2391c1d483c10af210648d4849b092219940ea91a71ada468c0178093030d469e02e808922ca469a8d4c4cb086e) (ReplayFast.packedGroup 6 0x344995917b08da4c8a996c7cf09794cae015847d09063a8c1f58424a61f1edc03251a18b02160c98748bda03a1d4c0df443f917a3a8c01191a11b5a480470e88bd1d4600ac1f79313003a00546bb80bb087e021426283d3083a4c7e8b18d3e887f112421f8ddd1a7e022405d802b07de034498f841d07a611f48b2d16524e14c7e05587270e763d7423e880e887f01e41f7802b093a10fa45ed3130b1e3aa46d6803505ea0fe445e8ddd02824ba405b91690ea24c7c96c48bda402387445e9329817e34fa45ecdad0b1e3aa41f18049262600d417a88bca64f3aac990c6a90d3a474245ec6ff0e6e034408182d300920bd42c78ea907c64c4c6d68035203a1cc406880f1053a0c4445e8e94a63f14ac9008e1d037e4c4e6d68127026604c46ee8ea5233a3a52900c3f9240146766548cab0d4f1a94989458f8b1e1a9c755458f9b5a4c7c69f93211b5a034400e801501e6163c05b80bf017238746bb83fb24020214752813d233a4c9c751519da33a3772993c02308564c5e0d080b08b1f34fc9908dad262e034407987310e3e32a465580a1011602246fc8d7701c603ac0748ddd0cca163c3508ea48b1f034417a871307ba03cc015919d1d4610ac2c783d4a64336b49908ea5264b11bc2368ea1264710647535317808a4c5c6ee532187fa1ae435992011ca94c7e09981311d4a1ae474a5317805200ac0248047262e3a8c738811707e2164c1eb531980921c4a98bc049008e3a8c3e48e70a3b337746548cab23b110fe1e9843f099548060a580cd25d14676068872b0e6e462a8c0c74107950bd617a8e9504563aa41118e5d043a39c410b8ca919564804070919d0c8e4602900c2f51d2a0874738821700524804107528f9e96040a900c2f51d2a088c72e822b1d5200a410b92010b6607d2900c2f5051e3e4a8c0c0291f5e083c14a92009eeb12ec8c087ca85eb0bd435a8eaa8f93164c10842f585ea085c0148ea9043e4c5a2b9c3ed084b109c1e942f58046007400a8029005632a46558295251e397410c82251ce23aa417a84250b264c6473d86af0cc910969478e5d043239c417a82251d520a541698f751bba018c02f821701a232a46558ea306460c7c35786b91f423a946d684830f92109423787391d42257402d802b195232ac1fb83c10ae619940758df9251634fa98ec3f707814a3e347928ea6330fc41eb528f995632a414a928f0cca00a410b82c30cea07d2947c2d301d64a3c6fc5311a6223a9298acf4d03e94c4635b8eaaa51f017c7ba8ddd01a2040c39c895d00ae34fa7bac217195232ac7ba928f1d2a0bcc17b8e71043e086475493111cb94a3e7ba928f195232ac10e8223045639c472e8ea906024c527bac21726323a5409f8f7506514c6e00e801507e6416298cc2170052087498bcfaf1ce14c562ba91d0a6271ac48e8528f81b63dd40728f929eeb4c54754928f042e32a46558f7505e61a647389311043239727bad28f01ce32a46558f751ce208649898e5c9eeb04fc98a8ea9251e036c0728217195232ac2c893111ee94c5694780e7195232ac112822b1cba3a54989c68b05854a3e10b802926263aa410f822b1ce24a3c74a5313995232ac989867723a14c4e06d80e50c8e1a8c166531181ce00a48e882c323354c3e1088e70a61b0224050530b87f2132a984cd3f260f02e4050530587ea132a981c5471d554bb609792eca60304a467e8104a5ff08fc0425289824e460c94452fd85e64bee1188328a23f064488f52f9832e072a97bc41d085e35dc97ac089017202aa979c5bb0c5d4bc68e8811c8edf1bc43b752ef87de0f4a976c0d31f494bae0d292d285e3036c0d7811c85cf0bc417386649eef08e47bb487f92ba1e8c975487d90fe21f404252eb876e00340505169809245a2974c015003a0212973c1d50535004e009801b01090b0e16182b30cc94b760d492dca32f25748cb4589903a1fdc2c452e58d1a1a2c1eb52e3856607d2162c0ff056a0b1433252e18c26166a96fc12f23114b7624c92d2a5b7034c397873b01e2041c14e82d305354b661fc81410932132a8c2c3f723094b5e13680a8a5ab0bfc7d34713806a1c4a969c141223d1ebe3d187aea5a30d4c1b384e29e331a041b683111e321b72967c1a9223d462e24181048147028c8c5913ca59b035415280f08aeb15d47d452cb8282126408e52c980fe020c1e0802b01fd4b1e03e807b078200b40fa52c5806e04b402283e922294b0e09480d919fa040a839c0f320e612e2960c4a101ce047295fc0e31f454af61ec83db00fa009c05952bb88660f4a7aec07d1eb94ae610c81cf03c94ade2199016a2fb049c8be4fa5837e3e9407952b587d610cc8554f67819e3d9a959c20f004a02ca958c03907ca4072957c09101514ab67c5820ea5574aac654839d197d4aae1cc839b19494aa6241914b8176452a953c31f24f14a8e026804f22c11f5622b87d4a5434a8495152a5961e0d945a752a393c20d944e752a186d20db44de529f86d20db456e4c7f809a038c7ed8159023531ee4d583691375307e63f8c7b197e0a9c60f529d9e2e1b7a94dc5e504c645541305299983204cc6365297854604c40785295824e4a260698102a0fb4a2483e8c88a5270a9c89e5291826e04bc614528f85e60842946c0bf2517022c05051558ac2159c8aa4c7f98fe308c1508c1a98ff)) (q (ReplayFast.packedGroup 6 0x4cd431e83311d4740dc751533586aa0dbc3038245206220b43c58b930dba20fc79792d106622ac431b86d10be22e5c999c5bb11a1414e11d9052893f127c08f532fa38a3eba995c57d078142360d2908ca6531a5c2ce5327836202d2992c08301023ebc014811ea63f01140968710a62f073c0f153118d161662984c59307a9405e064842f0356405a983c57703e9450e06a813322854c0e4ae91a0a5ef09a49574f67829603347f1458b847a3d9a04cc09b013217b2214c58b08520f52972c28d005d3e0e3078f82a4ef49dc1565059827a4162861c6cb21854a3e8358f872513058c0af8fda812b031c04a4fd39fa6187a8ecc2730c39470632686550d7d46a61f683d4a33b451406c928e96cf46644f4851b16cd466628485010a0a2792751c8470dc132a696092cf09c91e562f891ec8d4f093c04e458f8e861caa21fc0d325110bd6093919881f304fc177811a816732a465580b31bba03e49938ea481f302cc6ee80db1b5a0bd499280f885eb0f843ca8ea281f31a9c0598ddd01b636b407c807f00f60bd4068843f1d46012438993291c3a06740e580b31bba10fc75186a70092036c6d680d105ea1c4c99493031c3910fe35380b31bba036c6d682f501a2163c21f8d7700861c4a21fc02b01f2020c21f847d25752af639a87d3097d163e01580f9010610fc23e91a907a510fe35380b31bba036c6d6803501f20bd4068843f1d461e5455e8ea9046608e411f858f1ce2397474a8ea5008e0a948ce80f50e621cd480e87d3097214ac7558627232646a669f842b017235da8cecabd1d52163c75280b31bba036c9928dac9caf25749454abd957a3a940598ddd01b636b49928abd1d4a10fc75187950d4e02cc6ee80db1b5a03447ba4abd8b4210fc75180b31bba036c6d680f9010600ac6548cab233a127474a83d307ae4b9430991d10b361be433a8677045a3a8472e856b054a2af23cac0b31bba03e403f808300561e5475483e91d4a12748d447958166377435380db1b5a03e417a80d1046608e411f8e711cba3a54152858f1d4a4c9407a87310eb644f22c7c0b323b110fe0598ddd01ca039c6548cab087e0f841f1858e887f02cc6ee80db1b5a00d417a80490d4e03e421f8e71045a39741188e9501c637e49668731203a4ca470e819d0f2910fe07c807b004610fc6bb80af016606c46ee443f8166377421f8e570176067470e4e57816637740718df90122012435380db1b5a00d417a87110e4e4b5c0d98e9e887f02cc6ee80e31bf2012435380db1b5a00d417a87951c3a02ec388871d087d1e5607c807f00f61e52353c0b31bba036c6d68ca9195604cc0988ea50d4e3a52059cca9195602cc093812b025a36b474a917b1d49109639392ae8167109475280b30d3a3aaa059d1c11d2a03e42128ea502020bd40688ca9195602cc11982390d5a395c72e8fa11b5a0a948dfc319237e1e0a059d1c1016611f407c808300fe109475292f70166470423e80f9010601fc2128ea50d52132c2a08e54a5ef1af429f84caa383109498851a581d646928d0c089260d109605984831d4600ac07c808308fa1092059d1a11d4a04b40598e1d01f201ec0688023238236b406e8df91a7e022c08287390e7a257439492f7260e4c5c6bb51c1a3423a9409680d1264a03cc395873723423a9409680d1020946868d08e95025602cc70e855301f201fc03d80d10396055c082873912ba06846fc8d7701224c228d0c0b31c3a154c07c807b23423a7c0d18f6ea34303e41188e71046e39740e7823f1d52020c17a802b05be468439f8767040a47048eb85811d4649d46bb51a181a2042a059c0b31bf203e403d80d1004649c439c895d234234fc05f80a1011235dc0d580b0a34310742178d7701764c7a2c7cea50d423aa2059c58f1aee10bc07c807b004602ca8b2c1cf0401163e05d80d124e21ce44ae843f8122028469f40f981a210fc06e80db1bf237742c78e1d01f235dc05d809123423a949978d3f22ca11f429e8f5ca3434cac2c78e1d01f235dc05d843f01b6377409480dd1bf2011417a80d100564ccc75193351d4e1064750803907ca4ac437f873d0e46468299ac0bb02520344015852d037e4c043a6847d0e460f4c20e9144a667163c70e80f91aee02ec21f80db1bba04a402282f501a2462c1f0873d203a00cc69f532b8b1e387407c8d77017610fc06d8ddd0252011417a80d107da0fe41f98ea31d4a3a848c592b10e7903e60648d3f087e4cbc75280f91d42036c6ee858f1c3a04a402282f501a200ac05f92b10e7a04148c5847d26554cbe00e8015028e4c661fc808481f310fc1f980f925d14c4e1f78084a4031c348e6c95d251946868a28105083a11f41e9517b8d4a1ac47d0458f887e050c06d8ddd003a005490080cd26363a940428ea1025a0f741fd83ed1d523a8c24183a722f61e842c7846b02fe3a9a8bdc43f01b6377406880290f5a1cdc1e5810705a646822c7c43f00520eec2b4856b1cba03ec0fa443f85ea034400e80151b5a163c7549313087e3a941f4917b239a4cbc09e80cd2636021475083ed08de4c6475153318e9e06fa997d17b01c606128e6c02322f634fc05b80bf017238748e68d76a6470fb495d4573894a15ca8bdc43f1d4a4c4c6d680d1005637749918ea108de45ec23e8483265715cc75153239bba10fc75293131b5a) (q (ReplayFast.packedGroup 6 0x4fd69fa906aa8574ce49a754298c0e1b727f7c6991fdd4cfe303933ea84f17e42f8844ea2bf47d441645d58baa191440f90371082484a2eac5d522bd5086a108b4f06de2912a12c36f133d4cfe3028a5489c74cfc27154239dd23b842378db4a8430da41b38a80a83f02ec96150e382ce438a7c7c07d1f1d507622283c0a8370dfc34a86eea8331a541bf8ff2a82f48cc5dd541588aa3d8aa09c03f08352d9e5b389e90a2e27fa5b3c51d16cd50461b0828b049a4a3c13181e92085503e37581b6a783034c09393c0a03f407c08243cf879e4292a06c14b0395502e2748da6863b0a2407e831d059950263088598a6ff09cc9bf53ada75a04123f4c7f30fd1501e01f803d0afd50160dc8184a8070df47db540180d200ba9ffc14501fd4ff60b3835d0315045e08b845f01d94fee56593f9a5a229e248bc69b122d4fde36987798ef220e27f3c65305220de47f3816b107605a47ed53f582b60e227dfc24d06be3efc50653f382b6438a7b1c35506ca0a1c3438f611ec61b429f3cf5b27cd2316143866b11894fc69688a8a84a71a3433b828b04a641a29f7c6130b314fb61b09044a5cb4b9433253eb8cd64fa622a90e0a7cf17543208330918b115446253e586ce269a9f1d153073e077c138825e83ef04040fb830ca7c31a3c33b831f0d813a669d98e98a7bf13b487d537589da4dd2834c28b20d14f760b68fe6a7b710dc52d53d9906a1fcc9ebc2730bfa187a9ead35d21754f4e7e986d0a7a3182440453cf86220ab22cfc04f00a2167a9e6c5eb04bd4f2e10087658eca1cf29cbc457272d4f2606191b6a78f059c9ac53b3a7663aba858c35f21614f160e88308a78707441074a73945223445394d139a2606fa726c391073a39329e0d13102054efe06a80f095432d444688aa0a1c3156c87053bd8ece1c02845c02b005a422a9ddc2730bfa4b4474b8790a773104c20892e5005e07a416550fd8cee43f29dbc69f05894ed60778478a7670e4c71353b186ce091419a53af8ff6206a86bc36521ad4eb6008873ca7571e6454553a988b619929d3c295005d167634c859ca74b13542eb8334a74717ec30d53a18bae0cda3f8c7f10c354386341881e8edb09bc3b685869f6b3ed43f9826f0c3a07dc8705395a7324e529cfc5a111a14e7630886910b354e6e06e80fea7330d840e380fd27054e5e20084d4a72b1784131803103de110a9c9c5eb04c54dc69b8816ea72300f4132538f805605ba87cd1a502dd19e633c90f8a71b0e6c1c68e4ca71707a41315389858209929c3c0e301f14e16148911aa70713d40c750bb86b642ea761c5fb0c3d07b633c81ec9d2f1fcc30f4e2f9d863a5c1cd8e2ea7030fd41e0537f8bfa18729bec5b326f71a2c2cd41ed9e9a07b42be5379828e03fa1e7c051079e00ba9bbc231041d4dd622b84d4a6e73a941c78e24a6e3009c232536f8726367279ac15b1fcd07b60f68f349fcf0a441bc834e9fb33f6422c8fe68eff0b8c1378fb50efd47f632391fca6db04fc08e4ad995b20da41b28af695b32cc41b68ad8a6d7036c08e53698d023c5c7ad86dd0ba640a29b3c78b105a3d6c78b86690be642a419a863d0ba61b729b2c5f30cd215ba8ecc5fd23b14d8e204841aa6c310247c3535f805a0ebc9a1535d87120e0c9adc15b26b30a2c83544438892110a9abc24d04b94d561aa82450f1640ac81453538de64d4634486eea69f0d54368882d1eb60da434090290ba6113a99dc82d0ba64cea328c65107454d3630185a323b142c627890c8889f42c436e444d889a113a9a5d1ed2056442a96dc29120d516262ad8588a3b7049c96d45e78b82476a04dc5e7013542fe2f890bea68317c49a04f7582663dd28dfc12b237d028e10c80a2858b05141624fa5825e3e92860c4ef2181094e36582529d17014474547058c0e1c127acc6811eb11e661a98798a4670d8491951d98be24762980c0d9260121fe05f887ea37b04a48de520f8c0a483a8afc5cf22bd4d0e3089342a0b3013482c52cd82624b329a4c0c10141462e096918aa527086494952b3818e4aca9a3c12f01e5458e05c9162a3730f848dc51d5844647528b8c3f722e140ce2769032893f050424f5327885e4c9a984c3f126114c1e11c930688530fc4214519b8472466a353c40b0d4d4b8e11b92e285e304ec17852d98a7a4b623e4c2330f9144f610c913ca56f06ac95b524b8282492a9a2c1452375391e18f8e469037180440d5141827e450240bc67d102d203e093880e8953010c254493b87d624ea865c3f524c542ae33c90ca9f7b0fac85543ad87da0eb27d8c1d11f613d661b98f591f794d0e34890a48137469404d816ea45f0d6413990911c9142fe85f922ea5cb0a3c9725043880e410c0af834ca68342c4917457b8af617c45cb457ba6862ca41af824d0b8e24dc49a85f326822e4c558857b20260d645cc82711e322bc47df89f48af71bc42bd5073826641ca824c5610812208c20d85ed02c205941de90488f330d9c3cc92d0a6874cd45cc86f126824cd45cc85f3172624dc49a857b8c1a1a242dd867525e615ec35e8c8d04fa228a9a0c361126e24d42f9923317254cfe81b88390da54cf60e181c101094cee7ad8330a46719e40f982632466093c125802f051e03ec1685335a66a297a7abcf570dc54ce62e385cd22b94cde34c859ea66b181c1b7824506aa) (ReplayFast.packedGroup 6 0x1074034869100de1144489804f0746539c4ee54e9922617cc3348691121e53a4484921f121a145443054e98a1a241ca4a890ca9cf17cc348890f123e408c41f870323c2241a348c691121a13f44304691a9d2539a2cfc6110d22167aa74c4ed120d539ea7494e7120553a643085090a0613f448f890915422432a73c50710c153962da93108ef31de41574f77807a3ddaa71c3ef0b2a127401583d2a9c308c47d753138d020db48415025a04a02aa2cdc6750b66166a874c39b072a3b7a7e5c2db04091ff606d90e88f03014498947098c120a1c1b2868703fe3f0c3fb87fd1e5e1c243c0877d1f963f1aa6fc5eb28251fb627787eca9bb04fc96754db88b24382137c60304dd53663038f94a9af0c140d38308902f3fe47ef8816a7cf0fb41eb52e5850a19b4a2b4fc38d063f0a7b2c6770d92178c20992e48bab115433f85d485c71a141714f319e621b8a385c3671d6119063688835105a4f9ca52463f8ab217cc7f8878a866f1c2c19b46398c7e18cc31c86411ec94d3e968948126fd456e334934e9f2b3e54a6b863722b5535e36e86311f29535681f820ea9a717c436842978fba21143ef9037296109be1b8877d03fe42041374251852e09441a74fc38c023f0aa68c40109a53ff62f98ffca7531b249d4545d81de0aba31dc6430c7618d41aa933b86d24ce4a2e933b0da1533e33b803d00760b3a7cfc15b20d1166e34886111f3e166aa66d02b28e51bf639786fd00a603c2a65c9c5281626faa64c04718614ebe2f98245275d531e1b08264a98b17cca4a54c386aa2cc2a60c22f04fd52fea19899ca97b13b485e54bb86aa0da47fd54b986aa0da42274f41a01e3d02a5bc36f133952d63028607147952ce1aa878a8fd70db43f554b186d21232a57c60706de1b82a56c7710dc152ae2f991e0a26b12bc89a54a986ea1b82a53c36d1ff22772817c4ed1e3a1f7488c448d8dc21b7c2e9902e83ef07dc24654a5848a4f42a51c20d09da40d2a4ec455293952860ae90c4a263034c0939130a93b12bc23b47878eb61e1a9b3c36926cd42d633f90b4a93317e4370549588ae13b490e5493a3c2202c7a754918b4651eaa47c5ef06aa4f643c553af8ab213b49e8883521794bfe22b84e924394bce9d787daa1f31a04a15416d82da4d6284bc5f123c140e640586d29eaf4e54a08487390e61caa7a2c36906aa1b743b8914e991b3d5c76a4aa188022a82120c1ef04812d6633a860d0d122d2a524c5f127ad277652489dc96a31a343604b4b8b764bcc4b8909720721af25a1c09921f12ce60718b2d812605ba590c3fb25fd2a863028fd894932a8459c8f45169629245ac867f16a22cb422a866b216a12bc5a18b210f8211dc5abc3b5287d2d467a28b4b09de2cb2590ca4916b22a8459c867f1e2e523c36d4a498d1229245ab86f128322c842f98b510b7623446464a499e8a2d2c2f8949514912c867a28b4b15422ce428e851516422d0c2758459293248727a2cf450a122d627a2caa1167219fc59684fd216a2d0a550caa10a062d2a550d49d0a362d64a498aa1105a403c78b8f4529212a8659684ef229e478485e85f116a22d5c2dd83591541527e27590bca93b1464590549b8dc240cc41f54998cd62cb2a4bc3fb20f148be188922ea92b4f642f891e11659524e27594918a1e2d0aa47c60714915236117860e98630864618400f8e761d8c007548b811202a2a44c12102361a348e854879d7a36c42378eb6a90b0e547654fa581fe0612233c0110e92054a06bc0d708ce3e929fad3f52235520e22c89509a0b16849b28d05217952063f98790a8ff034c3894f2786aa3c9a8ccc4591ec53c9e79787031e4e40a22bcc2190af12d9e8cc8b669efb1b247be46e38cfe1b8a7f3c5e51fcd4b8e0ea92e285c70a1c171877c8bb309142ec877ca8131a44a0445c98b9247b2a2ad3910d9213cca2a4db988d636e2a3ed02b0ef951ee2fb861aa8f302448b347018fc21c02a3bd00f281551d6093912f81a644baa39c245066151c60ae9452a14f0d5485386d285570d4c155460f84963eba206c60f0819480e468920323f515c61da8570a8df177c20d53ad825a4eb2a36c151031551ae1f487108af3073c2bc81e48dc71814371542b850e0dcca15546984aa17b2a33c0dd26f151964cb910d1345518e1e1841ea8c3274488689dca8bf04ec08f545da672113a8afc45722bd516e1229456a89f0074a27545981ca048aa2bc33120561b5a8afc4ed0b9d452607f807f03e9173e8a485c90b9e457c3675455a88241229a0c5f92681514e279818aa8a317c4367544f80d603faa26c23b1f2d43762ac90dd2179512e2fc860516f144b6896883285c707fc3c7906505c5512622b8455174d505e3b88f42a1ff3cbc38190ff066142fe2fc90be92b325644ad85f3282d452640e881f107e20cc8a453ef8d324fbaa23c285055d45761ba8607048a45729e8c40127a1511634a94438dde185429051f58c0e47d28a4d1490d9d484e78b8f5b242551062f08260a87f13cc9b144e386ae138aa1ec28521ba47b2959c22f256550ee148816720d54bde05e92f6a74f0a4c9d354398a1e0e12a1bc0bb037d50d61b48f2ca6d71a4c33242b7856e1992168c03d00760b42852c13b26d50f461e886970c264292a19c36f285150c61aa8359153950be6df8f0d08de3c02a16d2d11501))))) (q (q (q (ReplayFast.packedGroup 6 0x49f40fd82df27924242928c563053e159c1088ced193e4ab42f28ce3006249440a29319985a11bc93994c2a55b0a7c2b18abca4a31794018808504fa5462611cc2d08de49f45334abd9202262c0ff88b282d705ac93c829d058233b46118cf9185a344437b86b70a5634241f2813308de2af407b4c2382d649e415e803d0ac6308ca7e8ce706aa535c2d1898b24e62772611c16b007a49e415e823724a20b042f2898f24e62d6c193835504c2308c955c0cf263105aea7e816aa4cb499460c528f9a2233ec2b58c8a82d705ac2b1829f0ace08ec1088ced0ac2344467d8c8b194215ac5ec8b1503fe2a1262acc5518e105ae67685611a2233ec6458cb90ad62f6c1398a8482d305a40b58fda99db15842b18ced292d33762f282629847337466b846f184549ce2f2866124e549f65d181ff15ed33b62238ceca11315842b183fb24f93f5e0cf8f6e9a170a7c2f286610ace15944588a3b11660d945268fd7069d33b6955908914ce2a0467686b50d720a7c1c4928f1a1629ba955cced0d6a1ae414f8b0f15ee0e249478d0b15f9422667686b50d72158c14f8567047e08442d083830712422465081ff17464a3c5db8d0b895e342a947c6b907f606cc9355089853e17942b18f9f211133b6676928f0d6a0a7c2f290f7236a33ba947cced0d6a0a7c2f28a3b21ee29341b28cee99db15942b0931d0d6a1ae42b1829f0ace08fc10885a10ca6192c194808112220514844926b19424a3c676925b14cd4a3e35c86b50aca158498e829f24b62bda676c56303fe2e8c5db836b095e33b2844cad117aa2a048448b0ea4cf0e6c66b526186b20d54552525f8bb6178c3308aa511be4a3a92dd267185d0a7e955829ea2c318b400c9160860b159c2b2807128010bc615e8260853f0bc42b18567053e491414f8cc72546194c2ed85e30bca1984182819b24b60e1c018928ea4b7331c0cd817325b60e1a12ec5e504b90a7e14f9500996b08cc107429f853e2604178855324b52606329864b0d82189c35f42f1853e0bc492f86530c96260435e862d1969497e63889818c56189c92342f1853e194c2b1864b0b424aac36086bd095a1bd44c0862d2a2e497c1788bd524b6317462c83970f1620dc3838534a4b700f41fc92a30ca61984066814b010a08b49d5830485e30a7c32585a10ca61b0435e86f524be00f495182f107f2194c33085610ace07d47d4926100fe0c1418495132a22496a92fc6530b42192c36083f9053e1af431686610ac2546c7d483092a26194c3308309060a06e401e92a30ac6318464792ad24be287aa8dc6530b42192c14f86bd0c5a1984a8d8cb186c20b32647ccc5073a32c42c18c8e998b32442c18cc4aa3706e41638c60aa33179413055178ca61684955864b053e1af4a8ac62d2a01544e2b18565093a0f5aa81cc770ad632627f3c5630ace49124c0d2ab0ac20a7c329864b0b421af437a8bd113021b04a818fe716aa0d549518bc7095a544c2974bc78ac226045e355138ac21f94381914f173d540e2b08a1aa5574aaca81550f87e6498aa6bc561130a26042ed85e30cc20d549478b54a55709c4187829f063e535c95595098c5a0062a6bc6530cc2158446f898510760d641b19091a1221e2a955c29f0c5a4582939d2890699458682f80cf1145331e2b18567248a4582178c36105e131569398c5485e34f8418f864b0ca619842b18567059a0b2c0a38cc7046a4aac13e820f01b6021418284c305e2535c8524cc78cc2192c1668c61198e47cca7fc1711cf14eaea888308a4bf044c0d78e78978f139c27584c7178d495e2f1841aa39308e47bb8f1b87fa4722263c5670aca3c6a14fc5610ac6497ca4b925f053e194c32584c724ae150c35d52578d6e53fc68844c78642194c33086590ac2158c3258bd90a86344469b84c709823a2c68185831e063282155c28505550a7e37b925f0ac2158ca4b93ab0ac2158c14f8bd124ae2f5214fd25f1a2234dc9d585630ac253fc5ec831f15a626144c092a7191612b4724866d10661f0c93088a309862ed4928845527d613bc14f8478a9ff4a9c645856b219633ea92fc6530cc2192ca84923f2a1a53f435f94ff07fa0c14184950f24be54460cd81caaa1f194c32586bf07fa154c92f550d8ac2158ca85c07d00f6171278dd0e71e35331e0a580c50ca619840e5819f198d5426329864b0d7a1b042a886f6a9af069c73c52ad8cc2194c182833d29ae0e1a955c5e50ac6159c9564c61a556318462e839718b14eae4c693ab16b6263ca83c5db0bc6198494753ab8ca6198432593ab29fa541ca7f86bf060a0c241fe925f03362882956d2ad22c1541e329864b0d794eaea81831f2755321e643856b19ed48066348bf5189e02fc0979200a7572b5418793aaaa0b00249a353ab84e24eaaa81d2a72a03179412f54ff8ca615842b1864b04661afc656c3fd0b8931966608cad073a3192a7ec5430ded53ee1fc8450a0af0fe482b54f98be23fb2a7bcfb9229d53d675f8ef9072a394aa78c15b29e153ce2d99190a9e30de4148824d069d53be1aa86d4a9db0afc1944f49a74e3d22a75c5c10b860212a74c1ff11194156037806b09951a4682a89030d2201ac03784cb0a32218282ad0550cd6241a82ac69120aa539e48784ef120d41562568691121e539c7c486750d9e1b4c2f8891b0b7641542be54e7a9d2) (ReplayFast.packedGroup 6 0x2f46348c0f0aae06640e5478382661d5635b8cf48c5333ec11d8c99008e00d435a8c2319f21adc10f8cf502661c3405b816a8aab0bcc169929518810806023821f0e1902b6023804519320bcc6204015815a080416982db05ae30746208ceb002a00742aa9507070115560cd819919d60a7c6074201840232040e7821d12020c643c381e0840308d467d80cb02d718b413f40ad99f61e0c0568125026a04e40958c6919ea31042aa804d01b605ac0cc903a815b1d5431480ad043a011c5fa80330e1a1bfc4ae875f0402002c05046298f0600ec2f185e505a60b6c16b8c4119d6013406d87fd1fb606bc0d3809c815b08742b0856307ba33ec6118c4105b618a46118c4100c201741ee8cf918360f8c067862d0aa233cc228841d0856303c056800f0e4d1e0e18782cd0f060b6c6208c2719020a940989281008e1d5467d8c31184715842b183dd17b218a467c4bd987ba306c1f1951319e50b36330864b04b60b348aa4783984e04c410e8c81039e0a94100875f0f060c625dbc0d31d99240614e915519020a945ec4755843a2edc64081cf178e1d54634875f120208046208311183a036c0718c27189e4b34398875b2279307616982db05ae3104675813d0336046a3aacbc718d21d545db8c81039e44f48ea8bd98542309c0be8cd6978f02fc5fa4bb7976e32bc0608bf4976f0c3c330864b04b6455466b8bf5059a0e641c580b918d233ec6758c0f0286155c0cf903a8c5308f431485c4945f04bc0784989a4a208446618983873a32ba480c21d05b608022d6c1591fb514de1b68a2e853f158c2b3826d042a32620b5c03b29fd05a60b4816b06d605ac1b18d0b134d05a614f8a3b053e23fc480816b06c6179433091b5069e05a44e7416b82d60a7c2d688ff12020d444c4416b82d6339c0b5829f19de0d7c1c1416b853e158c2d68b170ac22c540b585a10a6e0d442f9878b106a1fcc4c182710c522edc58c49838bca0a7c2b085ad162a05ac2d0853706a21e2c41a8f6b26ca077c12f416b82d614de14f85ad11fe2404939829f0b5a2b8c1aa838319a105ae14f85ad0ac62c5c2b08b15178e168c58c86f5161e194c0b5864b0d8212b447f89010cbe198432c856506a21e2c41b8707130614dc5ec81b91eda096c6478c6f07de0f54a89818302f610ac7434983853e23fc480898297b30a7c2d68563162e158458a8bc70b46545458c4bc7853e16b42b08b150be619a45e383510f1620d47b593650ada077c5ec829f0ac22c540b586610c9649548308a9297b30ed492f4bc7853e16b447f890119c626261aa927315c5260e27384eb098e2c1a108c5630ace08bc10845afa99e2372049c03b0ace159404980dd005d16b62d6835f0b5d16b62d6829f0b5e05ac1c18cc106220d8451645af931233442d7829f070516be4c4816b197e16bc14f89830622237493949838cc217941a68cbf0b5e158c32594cf05960b340b48f6d130516be026804f0b5d26264c4835924992ede2fb861c957b30dc6228583188526262d688b30cc216b42f28989069a0d54526498982d61984a678355251229324c1c7fd0b5d16b62b1829f0ace08544c18383192e15840ff8bd926aa16b24c1c66120d6158c2b3829f042a05ac4c18c91192e0e2419e8195192a0e6462b4983853e158c55e81ff13124a222d7cc3d05b632522d6c9dd03fe293223ac08101060ca2234cc6b18ae160c63841fba0e22e620decc231a2105ae0b5926307e605ae616816b057a49e20b5cc2d06a205ac676830f053e176c2b085ad130a2c540de80ef057e4804569823b050618bc37a8bd1178e19b49fb82ac837b342435b8d09053e15842d68b150ac62f644c1925119da41f49438c2d06a207ec0b58619173e150c5e88c1b183a06f4614847508d2453c2d78833100243947b88283176d06f6237846b096e30ac89f81bd0302306260ecc1b184e33d4236813319ee44fc0de818118d1306e1f383e919e92ede5db8c1b257232742378c1c976f320495c8c988b5b34242b181fb053e4944a818c2d190e480484e8c830b060f8c0b586190ca6197c35b8ba30a8632145ea8cf5095e2edc2d684ab053a04fc1945201828a53b22d6c563053e4944a818ced20fa2e8c35b85ad190a20046408f712279321e93e81fb053e4944a81909d1906160c2b18ced02d6176c11d862f1746150c5ea83e3008e41f49438c2d0d6e32142778c27190e05ec0c09200a4fb30b492fc5e30306106a928c5630ace48e284ec16b0ac615941f6843907a9320e679856b190534266168ced02d6176c317825b019e08ec14f8653213a158469b814d251e416a616cced0ca6192c6168d090d75493646e835524bd32162b58c1b990a11bc60d4d0982d618b4a8c4c8997ea2fe42378be0985b1adc0a681fb02d633b414f86530bb6158c2b385650c5e427411d80cf04224ba40098019005e1e044c58c239942160c68141fb99da344435b8ced19f20a7c2b185671a1230b410881fb193e020464494ed18453226616829f03f60204194807700de33b46848cf919c633741609318985b179492641fb99da33e468483e5007205ac30c829f0ac6159c1088c9f008e4ab4928835103f60ca4a76829d057a30b4644813308de30c44a380b7010907ee02383e5007233b4187829f0ac2158c0928149028a04fc6388c2d188a11bc5cf8ba315ee)) (q (ReplayFast.packedGroup 6 0x179439080c1007631648b58a90916b11bc21f403b916a00ec05b89831a6e05ae11d816a916b260c01d8bd88ad7327c16d8cc884230d84194403b93121c8406080b9016e2f7c01d8c09029606840e5403b8e4202e405b898917be49742b5803b1fce08ec4c183f904fe18b45f188b4807715ac4c18cc704222af401d8bef116b304c6088583180d00ee10886610ac200f4a67803b18de3314467831111e900ee33094cf007600f464f925519920b6c45a456b93060fe433085610ac63f9c5f68cc716222fbc01e803b12f6533c47b88d524aa00541da856b2a0632cc16d8c3497df012c4c183f90ca6192c3ab86bd0c5a10bc8c94b11998e00542b085631802304c6038c0b05b623e458888f70ad61d5c11a8c0497db08ec1fc827f0c5a30545f1c04b0032414a5efc3f913121c8406080b900ba02dc6018c59085e11443168c729313017400a83b50bc6106c2a7854d18e51c863908bf724ba2624056472180ba2f9c5f68bdf03421c8402c80b70a8a50345f18be101a600541da8c8923852fb6390801517c60ed42f18bef083601745f380bd17da2f8402c818117e644bc14e82a722aa2fa25f7c05d17ce151423e848317f22fae0a5930a8e4301743908be6952300541da92568e4300541da85e30e41017602e8015017e02ec6148bdf13063f9c5fd8beb18e22fdc1d3858319022f8c80b8be501b22a445f783cb0e8249c25f7cc7117ee11f42418bf9053f14f414f4a91817e32045f1805d01762f7c6148fe717d6260c5fd8c7117ee160c63c8015074e012c05b86610ac6192c5f08c8309062fe41fc9053059a2fbc1678cc717d20a9416d8a90990746044074c79802a15842b1803d18f225ea640c0bf01764c9c5ef4c798ad62fa202dc05d00b61f842d54c4580b201746224c71885631a2637c015076a320c2c1950298d3158c2b291a893070fec4c14c45988a041262bc3a70791313e9e58102988b1cf43d983c885e308a4115822505e23292621c95d0e5a54140504c4187c64072178c5e518f20bc493c4c3d9e964a52613ce570e191c4e613871324dd30b62b08563185930de225950c986308fc7f14c2d9302171200ad50f002930a606180bf17d9309e02480471935044e0118113015d306e68992ae981f08fc7cb45ad82ae16b25fac19b01f12f66329864b0d812f1e093947e930715842b1862b1d1d1c4e17992508aab17cc3348ffa82e704f488f409387de544a00ac015184e00ec049871319ea260c0b9813b01b61294679804907c2495c0bc817f189e31a45fa8e79026e00cc05f81b1251a046c38e871119f61554661927f05e61ad483e498987da49aa4c1c6530cbe1d56026805109551c4e049849902e50a7e0a3930a812700546138093214a05ce6209257002a309c0bc817f189e05cc6344093802a309c01d85e30bca024c026813b01b64b3c0d88e6c812731040498713189d024e00a8c270076194c33080dd012605640d68fdb181e33ac027883b19320a7c16f88888e27005461385e30e261c860bf841a8e2731a42f1841b02e704a406c8015184e060c66b8bf501164a3438e87190e761d643a1810302a60b4c1a983991312330c64c927f227a3202049c04b012502b62b1856527cd005605680ef0cc2192c65880ad19860054634898302e6313c06a80ad198604c438980f10e621d6c07782cd1902158c2b39245227a326200ac0ad198604c42b185670e4200549228c988e4305cc62780d5015a330c098871301e21cc438f8caf18622fd2389c173189e02b46618555026203bc01a86530cbe198432c85610ac6159c2b2864b054a320401e82cd03ea49a444c8fa9195e020c67c8c9917ea0304023928b0e3a1c448b48bd919e649d47434173815a03bc330864b02e60b3c390929a82e71c4c63480ad01de1794166817304c11c8660d8713978e02b46618131006a158c2b38399073a335c657825b248a32045fa8c99054a073c39094c88aab15842b182170456089c67c8caf0c560fec2e240ad99f61c4c6578c2918d2030c0978c2d015a00d435a8cf9045215546208bd9203a1f3c35b8cf50eaa33dc236852d097d1d56657817b24cd15566148c69025e30b42aa872d01a60bd4078829d24f232041538cd702f633dc2368754985708a48b44c29985a178c0ba841a8e272fd42aa895d18521c4c9868c0e8e2730a43898c2d0aaa30ac634812f232d30ae84486530c9605240c9903b0aa6155c35d4c29985a02e480b8c0e8e2730b414e927919020a9c66b8713017e306e0b98c688e2715544ae80a1001230ac14e927919020a9c66b908919f2089461680ad19ea306c099871308da30a2616cc2d0aaa25746278bf501aa1cb461b80f0985b15544ae8c4f17ea30c46168cae986f01649454c3181824a2a616cc2d18d20a740668149189e2fd42aa895d04760ca494580b9181e012c8b0827e985b313c5fa91cd0aa902b602380ad24a23262615c6b719f528be06a8a2e985305ec67b4c2384623c0a60ed01d0e7a4a52314c2d32529155639c86290aaa4942314c6291882034c60e873907f20fb46118cf4983b18a4620873901a6194c33086590ac6192c60e8cf524d63a2c611d18b19e530763148c410e720534407890188fa14f4265478788fa203a3c1c0b9291518a667d8c990c5232bc10d813f008e00d435a8cf917b21e0c38680b70186) (q (ReplayFast.packedGroup 6 0x331e01b94c8998b19bca624c8d8cfe3232661c66b2929330633592fe997f19a486e484d80922132470d0cb11c130b61fd8c2c996717cc8ad4cb18cda0aaa1b8c0c51fad0b8e1b882e281e3049c0784caf81aa4a5a058c0c90161315e1ef8c56807f0fbc01f4ca58432459214ac0bb255d045e14a8116863b19dc18e4c9d8cee433a64dc6772185326633b92c8992f19dc8f94c958cee481a165c6770595323e33b919a8c8f1924325864d0c8e0b12643c66b22bd138e33684e2990b39349d94c3586c24e5260dc36d26d1026e2f1809a8e0b1a04382423d802e0ff411e875681e3034c0784b2187564c72588c5931d1515d633b8574931b0bcc83d497f9c8a0e4c76349778e063cbc1428f3723d925b633f933a92d313ac277893292cb25e427789488957191c32684aa839701ac03481ca928f0fb47e242fb85f619924a1c1cf162104760d9811c859f19dc167493f8932435249cc6ab0d3e474249ac1370a5a06fa498c0c51edd24ae09f92c1231a5222490c0171f56404204fc8c70746158c0f3809f088a5234218908e923b005c5904919a692002c0f1484d87c62132485c033184d0f2605d8c1a801b1ca43d980ab001a0f22482c22104ce459247fc3a707be0eea47dc231028a0ad419448f7846e0b04916934491eb00cc05c86fe816310ac05848e1828e0fd426586b10d4a1ae48bd82c5268a117499548dd8296150426586a522f6123c16248d9a88a148a467c68f0d811fe634d84ab023214922c2c5850ff2107a465c30322060c1a45fc69f0d56469245cc03500663472458c8ad1ca20e4471b48ad873a5212454c3e5076d227e05e80c11a31224e127825e911704fc84d9488834f069c9c3484d806e44522d7c12d020913563c990370fba20e426a85958b961b52221c26504c2074c0fa4077802e110a03ac017019e162c82986bc80e716ec8c84071802e0134678403f893a165401583d6807b19ac276903526e90066013840b24a6106a00bc017111601c403a827f0b5e006200bc017003201cc038803f00ea01dc855905b007a09c42d7c361272100f600b88b11fc224741b3835500320a7401e8c850b5d00f67f08017123a22c49aa88fe803301c403a801904fe213401e807704be537c27a84509107364477d826d1d2521e6336835728b521563369450909b213400b8019131a2154038807504fe005c4588e49105a3d6c968890b123921762d0939c909b21e428e88551c9220b47ad8019109a4b44456885c90f3006428e887890ab006446c88830be2215446593d710261c0c84b88be90ab215400b850911b9006600b801911162372447c69506f641da00cc03f20ea005c039807100ea01dc336888b02d222c482d89470be610e400c892b0dea22a44bb882d25fe3d6c4b492d1081224743118f8691171bc400c4887874616d434786f10ede0bb435e426f848a09ba421c2e70cca0ac44764667854a36c200bc0170c3222b400b86670bf2221c1a894d3106a1fcc2f893d71085221e2f8803d007e09949c982710836139c7e994509087210c443907f1105221e44580170f2a20b47ad828506ae1864038803d00ea42541988243111d210e45c8667007e210c449888b110e0a1c340837322be50fc44f48439172005c2f888430cba2382421c843002d22e600b86191159210e13988428ccf199c3358669280e24e2421c0170be217e42078e97108522b6038803d00ea0934447c27f04bd19761aa803186ea22b200bc0171172223c018836f112500c601f80310be641d449c4031917e00f4336865d006220fc38186cf0da2139c1a893932825197621c867d00321bd44498921126a24fc9a5865d0ac6182c48293611261231e30594e49173223c1b09509272122b612294d8911f005c4a142d18cd6528a018d4290dba181421c888e802f0b44018866b115a221c1b7860700ea005c7d7803f20ea0e8c47a88f70be619f42aa94b906b2370447048ad9fc241fc454882d1eb63c5c84a88ad11160d5424648ad9e2e425430386e0915300fc83a80190dea22a41ac878b229e25b2454c8cf2956232a453c67d28650b4601888ad11f60b444168f5b20fe2364453891929e221e2453c37522150b464bf94bd11722592018c0310cd601c403a827f1906242c48c403185a219ac03a801705a63ebc1d188a9007e41d445385f306da320c7fd888b06a2093401842d185a2103c41f87030812504c00c84e70c5a44141a89390917300fca1f47f583fe4c4a168c2d1186a0db43fa88b9113e231c30383591e3209c4485c35f272122e61b686810cd6457c140828323d621523fac6810cd622e4485828322bd0b46340866b0cee30d41b687f51216457c140836105a130d63358c8298030a0c61a497f980225fa642c30f2121320e3408355285532062fc861c978f01145e34c798d1616d435d4c71808a4082605cc0b083530d62ac9062985317c436a4c158cd65052609c66b0be25252608c5f12925302e20284508b5f237414485ae98130f1c7834c078cd64662602c683095e0f1c7dd4c03811202e48ca4c018cea501a5fcc69b0cee0a249d44bf386d213b41aa86dd0ee244125f7c04f009a198c32a830c97db0e9c03287b7231e0f225f1cfaf1f62075c12f4bdf8066010c93d4b11a3aa26268b792cc92f7408c3b894aa91ab00541da925a8e43109c634403b80ba) (ReplayFast.packedGroup 6 0x502428e8d9304fe37547c88e5b1b86367c2f889a924be264c9a789bc9b3f367c4cd899d132a264433691989b3f1864139836b1d6635046cf88249cbf1444a7d4e5b9cbe398c72d82251d3528ce51990530832061a50bc5a50b52285a15bc5e10bb60adc12f5267880a106a92fc9cb0b4627226cbd11d0e663ea41844d939b2e364a92ec3ef07b1422e12c85ec9cdf1254a044013a5d2004c0b74dd38cda534a2b2c0250ac9348601a8039006634826e4d3150e6639ba6cfc0b71ba6345a6c9cdc91b2604ac6cf4e5f9cc6397a75cc027271d376e0ec82f90535375e1fc8c0a8acb00a40b743d58aca0f526eac695119515962b2908a9ba710bc2284d61808a35826e1c0451bad36566e18ddb1b2a374c4a18dd49b2f04bc6cb4e638452088411388c11cc53ad61398c029d673acc75a83df1d713ace1f383e31d65397e4608e5ea4b702640174e6f8ace1992460c8c11cdd397e111822b1cbd49561f191a89baf01240238dd69ac3011c0218d60a4a73dc40f25251809e08bc0424d65a51602840448d64a49f185428e8b42a49b00d4941449b89360a526e4c131025e049c6e45245997632e43325233809e02127abce2b1d560e6474e4d398a3a1bda692cd1f1a8e349469c86b71eae34f2848cd7d22c6351a6b4c677064a1b0268bcd171ad202e46964ddf8d1e42426d7cddb0726377a6cbc1350252365a426c0f7109a1cc268bc0bf0176345a6d5cdab26de36ba887d10f0a4148b616c93c0a4433a7471583931d614836275880aa21f185428e910e9cab09c472a839b072e38da904c13f24112cb60d58b2ca4130bcc08f4d15817a030468a520781a6041a8f9c26b180531060248c40a3e3038c08f51eb894a048a8eac6751e9946a602280350dfe1e1e39b87870995468e30c86f6a13300e484c4a3382964c121bbca3315b60ddc5214a3386e60dd4519519b968e0d945834e7d9ef619dc17d4e738cee0aec3324e6f9ce639bc114821b1cf939be7398e6f043e3a6a739c21d0456089c7394fa783a23e9a47fd1a311fd31161d38c44801309a400442fb89260bea8c3d18706222aa28cbc129024e36728cac26b05be00228c3cb77163e29541718ae6a30309b4601516f83461bba8b5c223044e39828b2cb6904e629428b0c5a12811457e40a93a2a2b71804904504d88b24134a414b4b8cea2d2a5acc6f116b124760a480cd123944fe2b085ec856f19dc15b512f86b2453a7a5c04b1e95447e01a9284a22f07442c6804f080e51a288ac0e326d9440e24180d31ee9439e0a584ca92db0a141a9866d12d9414682883a1025204dc2454a29945214544c84a93850a0a1c5494303809a013c18150e5809e08cc04250dd89260c2286ac5fd0bf617dc52b50cf8cde19cc56950c9a53e4a92861c5d706612b8e5718283154942c62e586350d9a133a855c66d06ae43e284ec977107d426e0f1916f05e9425622d8cf0a12319dc18f86bc866b09141ba8334a11f0a141a983309e2b104478a480b8a66202c36a508986f61dba83fd20d0fb541ee03c8328859f0a2418f82cea0ef0db43408355050e306e60d9339105a53ba2eac673050a1752838c5ff1e71418e213851e8dfb0eac1e040078116054a002c23b046e0992000c007000a000c00086fd230d418600782cb051a3eba82dc0b92515416601980c12039415e09683e1090612f24bbc35712ed1fa62fd87e89e7f03640aa4c4f8ac219d433246dfa9e24b6c33e89f902ce282436f89a30c0e526a36fd4f10cfa0dbc4d140a9908a1b7c37087dd1e7d003e14482ca8013086c0078727015200240058c4ea0a7051c9825049893206748525043834640ea81ac2350595408634585b3202319d435e4845908a20dc27591169fdf190c199464186ce19027f0c63729a519061aa86409dd70d5477545b7845a4f0a104c2090b6e3fba7efc35b049a07cc13145918b223db27d5c35129a51fa629787e90c353bae2f893d90da9382e34e8fba9ab3382c7754d538cda3eaa69dcd531a76160c6ac4fdb8d121afa7ebcd271aae120c6aa4fc5846e0ca279cc35506d23ce436e4fbb9f424de2371c3770dc53eae01b803506ae511a7bfc0d902a53d9613582949eaf0b6c9e042a7a5260a9c3ad873101e11eee06c87230e6e4abc02c81028b5b1a0c1e38601080211643dd841e802f005c2d64f4b802e415a7a4c0172511131e00b84c69e6f005ca754f15802e3d92789c01726791e0600b87809e07005c7a44ecd802e43225acc01716b12d2e00b8b4a9d2f005c7ab440d802e10321e7c017079d3a4e00b93a69d17005c8584253802e094a743c017282139ee00b93b883db005c0f6444d802e113273cc01720b139b600b90429caf005c9194e4d802e414a6e0c0172091347600b8f149a33005c873458b802e162a63fc01718fd344e00b924e9a17005c9104d09802e39ea410c017104133ee00b8e8699f3005c73c48a3802e228a3abc0170ead177600b85dc99ef005c7894823802e208a203c017080d33d600b8f7e805f005c0174085802e0212679c01723e132363038c8c8dc707fc37143898c1a0e22418c669106133c6363936a8dc73f0c7ef86e299df084c86882330d851b3e2e685d3295a1b3a676d4ad29a533ae308820e99c7005c9554cd78256040a37ec0350df924661108918988702fc6214879850a21e2668c35725c9)))) (q (q (ReplayFast.packedGroup 6 0x168c5dd409b82ca281427689f48013002426291f701361ac435c86b70d1a130c30c81570d92116c285850d1cb611448c9849509324c6468a806911ca210c9d48f5705d24ca430b8dc1067e0ae46a38d7d1cea199e8c08eb0857312a49438d9705710cfe6c88d5d1106300a15cc229142e0e544128d4e82af4c6404d86b10d1a130c15c833f057e513c7dd843b02ad0cfe04d86b7001213148fb82b90d621ae434684c3091e10bc75a843b260a02140c38237067e3ae4995929e8573186472d809b0d6e002475a835102ca27a450289f50be20b420b2c4ef09d627ca04dc09b02ee059415bc45b1e8d059634681650c320adc32590cb0d7a54346eb42b78c320adc28b91930d1a026c36381650986123c15c8f9124fa497c9bc802925910ade004809b02fa0594292841d085e05be942909082cb026c30c86a926321bdc3638e0a82c30dac1b389bc8137002426291f7030e305c04d850b0876058433a816502c60cf405792cc82cb3ae47a44161982e026c2859319001213148fb81870d1a130c0b0848f067d058621d80131d724c4c7a4409ba632305c00484c523ee1a34261861908fa396c22891931a2a026c8f2850d092a12646c981610cee19d4356943f27024b1c016825f0bc216641c388cb1f5e386445682b682c31a349d4818702ca058428691e500d211f41b0816f0e660e1c45882b79cc249543338e9c82df50fc9d491e508b61b246e083bd1e060ada04dc6192326002426291f7030e026c33b867506be159475c81f527024a7a04dc009098a47dc0c3868d06be026c00484c523ee061c60b931908363ae434686bd230a224c12f816f0bd24692324c4c50c91305e98c835f001213148fb81870d52305a63ac273133e265c4cc899d189317c46604c178c321a3437b86c70a1a1b9c5a14649809a52242498f0282af17a468940098c324c9c0ab8649057e4de407080df004600aca278f7b0d621a9435b817d02ee053430c92e51a2a14648c9924506524c641698f0305da31d46248ca3182e04a4004415782ae1864993415782ae186428c92fe9d6b356c75f8eb51b1d397e94492e882af061c32486b7035a53d430c8519030e055c0ac83f908a20c148c9848f25ba056c0ae86490d621ae435286b708fa397c65d8d471b6235f46f09245238e476c8d04e5f9cbe09cc974ca5f09d6297272fc27325110ae635682b88c934ba4346931902fa397c30c8519091e464c32486ad199a0ae635082b91f75192698c83f91f221af49bc86490cea00a493e92c983ea4a7a72fd2e90c324b2434686a902fa397c993c5191cb5382e1b08e0a9cbf1bdc363940f009a036c7bd849319f2397a98cd0cb24ad4c4e33a85bf0d794ba628c92e90c324bfa982c969126e13b44ad52ff87f24be60668450a5d34b240c352e784963422972c499036d4b2628c92c8a59b10744589090a50b4a1494152c9a54a1864a7d80cd255b06b491052ab9d62378416c8e9ca44322c491052559bc251d46d84e5b819253ea460c8c11cb50cfe365833e9c6b364c71a8e291b8e367492a8e22a54b146c8d1529fa79a106a94bc80f26061ce28edd1db0e394a4e7158d71017a386279fc0911e7d4a2627784ed14e14a1e6b88d3323e63942942d241073a458c6a452839ae2458c699528187223be23f8c7f10add3f467e78fd1190108567d88215051a0b2a0f8c1f1232149f67c8925f26f200ac1e0527b819e09fa933c3fd0995301e6038924a49705ec72a50118be24f4a6ccd381230a404268bc419031d345668a8d169b2f04bc0948d98853f0f9c1f18efc81330a7c04c42bb857608e439940998a7a0262668c14d09950d1605d80bf1a35026634480990c323d74a7d86150dde144428e840507f2132c0a691b120aa334496e86c704fe0d141c0924b24ce05ec5a186751b2e0992933ceb907f2132c0a692670d5a2d0a933c6bd0cea3d269c09266868b1a2437786c7068a3d242f6527589c24dc215bc5e104be0adc9735273a6be119270cce2b1ae249bc6e880091c31210e42186bca38f1af4332814d238d334629e8cd0a4df38dc6e882db1c3149ae1d58464a4bf19d48c88fa1268a1af2668c689013218647ae94fb0a3a1444a2183f90996051c87381850d8e415421792d923e2101430a85ed0676090c8d8827f030e139c0c283630a3a1074848836119a1434e20490d2a49f0c443978a2ea333466476051f18c96198432f8cfa9a2b030c68a51999cea160c75d510f873a38627abc6bd1f420b123ccc3110f31395672a8f569f2319dc15f86bc9d931a2488748e58cca1af415888e49d3742047e34e9989e62d0a731d0330fc9397e15c86648a7f04ac29f4dc3881602726cfcc43266134f61c88e1c9467036ca2f46e586aa2a5a29fc2db0011026604c86190a7e3d748d886e504fe5462372c53f0d523d7437386e501321b1c30c83f929f6439c26585111fea493c0a381849043052c97c40998de646c47ae80990c320d8413f882081331bcc04c469d828247c204cc6e70d521a743638a33234a186404c8d350a3a14447fa816e9a6b3d74a7d4d259d3232141ca8ec899d707446754a33946618647ae861529f533461398991132a17c46684d1f9a4a347c69a82a51a7928ce3598a3323aa46c435486b71eba1b1c30c86eb1bae397c1b0818106be060c1fc84171ef253ec96c908b0bda) (ReplayFast.packedGroup 6 0xd4450a84ef141a502c3ee910699971b5485886d2994319b45584c1789d6287a5b7c36d081e3fe453e459586be165258dc67d2126408a2cac69316de143c60b83510b2a2ca42bd803114bd16561a8859508722c6c2758b5e963713ac5938369201a20fc4bb8361155d16566508b1b052e10e45af42978c760da40548297107e133c3818594963710e458d4ca18c0a287c59383691e724034318863d21fe20fa60bcb99172213ac1b08b3106a22adc33686d3105a3d6c9688a6696df143c104c693098a0d4460b8ca116de10e45b68b1f0cd613b48828369190620b45738f171ff208245bb4b6f898a0d44256843905e22c74335914f06d2320c4168ae51e2e3fe45b78209918e0824225878085e30d441784ca1982e1a4c18284c509860d44665895b167e33346508bba999b17cc0188a7099970d44651c4ed143d32860f88ca08d9f19ac8a783690d9d32862258084860b0d4425684ef0609305e3498c17194210e45bd4ca1982e1a4c1a88439164a453c4168f5b06c22ab463ad2d114b5305e3498351095a305c5a78bc10cd6115c276910510661f0c23b83b520ea2f442ac8c74982f12b43ea8351182e453c4168f5b06c24fea645c36728e520c641885f3294a20d263ac8310be620d462bd4a515011f5627487d498a70c940424c458be6330260bcb4717fb53dca054ae39e6e18ba50fcfe91fd61b4a3f4c11923dd1a4e1af800906a21a4c28791e302a22884a1a89de8d2700244a189fb0d26282c51089df14260da43f4494386a20024460c5190c922e945cb8b63165e2e3c200863b09d60a5c26746498c921a4e27684ef177d192634988c10c920da45a2464986d2115c5a6864916452306349866b11822d145df8b71229e1814367c6cf1de1230646087e916991a4e3498bca922b0da41b78a4a9183115c34987e916f20a5c4a847e9a0661ab641f80a88d27115c5eb8b810c93486c8a745bf88963cda182cf89229d0bc627582f1060a1f8c31a86311e810c16275903905e313ac297429f89d62e3a0dec1bd12f906be6c78def1c0a452c72940ed8be23f72049c68d098a01d2004c0ed0c3200241fc92350a2e142c06794c11fee09c41a8809b0126045e2f88fd3185103b630c800907f2146491a40938bf217dc50f4009801205ec00480930c321bdc08b865f0cc2060c24c80ed0a2e0a7a08ac04d022a06bc67c429f87f2179422886930609024e00481170302024c0bd847d18a62ff46398491188d024e08b85bf0012060400a8039219611f40498183197234446398c2f1a06030c178829f025e19222dfc00902f618640048117247e0ff4a8690e50ac2176c8e486b90306332c6508c8b18a6250c61741178012060408b43b3922a099c1358d74822f126408b41d9874e0f7c1e54117801205ec08b416f8e461e0a08bc1170d7200240c18d9303b21acc2d084e70c3212b423e85191cb634540b783b30b7e06fc2f887e88b7f1d343a7873712ba16fc8d086a71ac516fe691880f1a4d0be63d683ca83b323042df8117001213cc2628f4b0d661ae4666861907fa1714356816f083a12547cc8525207e184478d81d905f24d0a460c1170d6618648c9841d0d722b8c0b743b39b4a34cc6fb83b31ba11ede6d28e371ba2383c93782a5278116fe24c81170b7e13147a5800903061acc23e87b71b4a34cc6e892971ae11ede08b86b30b7e131435c800902f61edc279847d18ea37844608d468f6f3d2c20e816e8f674bd46be41178012060408b400d901e003439e41178932045a354c71d01491926024870d00ca1e8c3db83a722f20f2a08bc00902f6002408b818308fa19246e886190d5234b46f98d9d101e1ce439e895d0f664a2c05b8d1529f6106420e842b1c42315c71146a99bee34cc0608d3307663692324c1170c32002423e8649016e02fc0618d1529f6349c694841d0856106406c8d45188a350a324c00903061922353c74d0e9e1cdc4ae917f0209192626284c308fa1a9c6938d471a5604a430c80d924e21cf4394827504e6348c6ae91a9052a0f8c68d86491aa91a9e26284c308fa1a9c35488c1892237ea354c47d092204a430c827504e6381c6cd91a918060f8c6b386491c051a9e6e28d97251a1c64391871d006618646f88de1045245a41398deb0f06358c324c42b1cb5124609480d907ab04148e687388767203c82e928a85f703649384117801206048d1851723464a940048619098611448c98e5b082e106405b811706c20024279817b030639bc3548f4d0d8e1adc8ac86a70766375463a82fa8767124c24e83b30c910bee35486b71182131434684c3291236ac17d849107a90bee6c98e351d6646a46d741178c32130c004818308a202dc03484f3082e396c8d186c7254a05ec37485ed06c20cec35b86a905f6364c37486c708fa1a9c845824b07023424169811719e2376c63a8d951a3e042482e8d64967309cc1374ae3885e396a349ce5b1b850bee34986c70282474417d811a952717e46764a1786c23a5a10ad0d1042920862a0882092430304052490b95262b8a000c0bf000123d62f893a291cb010c47a48cb843245ca458c35526cd22b60d28b389127049c903488384324c5a0f8c5bf03e1210e1168cea8e670c0c49046978bfa3ed203ac3f900e9161630085848c2f02fc48543cf8d2e0f3a19fc6771cf50ae62f58e6c82af)) (q (ReplayFast.packedGroup 6 0xe541ce8d591db644e476241af905e23041ac81af0dee2a645998b47153619fc9998b410cd217cc878838f07160db4719831f15b52a6641788c1035e1bdc1ac8a99167a2a9422c933316aa19a42f98439243a2c9254cc35915c62a649998b37217a20b478b80a906de2902571c3591e4a42d43348ae326662caa571d0b5152d06be7298f0d071e3be483185230a3e3c240d681b3036a10746f78483035d230641783551dda3b9c72086f70c5a148c28f9063085e3a9c20e8ee31b060e5476d81ad036637fc9548de4905f13ac2778b2709de13ac5c8835515c90b76774852d1c8907ee0fd8b3515c62d3a0fdc8c1105e07ec7208eed0dee31945d88bc108b22e643358f63161e4f8418e85be83f707ec16e8b8395c62cd216ec8c105ba2e9c31d8b8b0cd63d8c57f93e122020c742df86f685bb13b45c184ed0c760da433f9019108220fc42387c50e061e74828878b05ba1bdc9998b9285bb0da48808e451dbe0e1428f841d05b920be4178c85166a2d3c54e8b3f0cfe116485c4c85918239046328ad10cda1b4c4168f5b285931961b490771db63cb429181b3036a3794a0f8d82905f23044178c45967e13b4594482f905e1c14572c36928da3cb2417c82f15851c162768b9885bb0da476f8f2d036606d46f38d85229602ec1e4867f2586457416e870495c72cfc85a8b2891830d5459a8b4f167e42d41aa8b28905f2e9c4b68bc08c930d544ec44c79abe09a46d44307990a349471943058c4617b2178cb4d06d22f5a13dcdef1ca638142488d5a841337ac6f885831bb104562b28eb901c6496a049c01507ce0f7c680400984120024261827b24c615841a88093126e25bc2f9843912520b44178895a812709ec04984c3098d024e13d83050012024c37884390a4a0d7c004827b012618b437886b702f606040c182090cbe198432c864b0d1a045467d81b5060e192208ac119022a19268648c648413130c13d926304120bc6279925684130d7c004827b0c92082437882f102d1082610485170c9209ec2b0809310de218c4348c4510e9082610486498a36130c13d926324ae09ec0b4856306a212b4273852f0fca1f8c7978f17204652c44ee44c7a4c6495a1adcb1d20ee2b92049c00904f6176c32584c50896024c571400986be09ec00484f315210c1627984c6801309ec2b0856300120d441828b9717a62f3c5a68bbf0cd617cc68994bb02d10c161b0830500120d4468189fa860b00241a8851b118109ee1ad850d06be130c262830504f619241a8825b0bce2294039869112f220bc4b746498c9209ec0048a128c93143c1adc27b0c9221c41ad46498c9209ec182827106a253c428d835d1a222e642bd8ab115e219b41b6831120153446324827b06ba146ca78835b12f2256c47988a711990d6e26184c5060a179c1ad48a78d020db41418c8686b709ec004835b1425173e81790330ba220fc370435b84f6344413d80090c9253c45868b970cd62efc276845717ae1a041b685cf05060d6a324c8a70c9209ec18284c5098621c42f348a78a36125432488c704f6229c4bc8691260a347a691c20b005d347e4b989438cfa41c2453c649060a131426185e68c9309ec0048a13001209ec5cb8bbf169a0d4468985190c911e361c98ef88d433c248f48e9084f70d7c13d86a1060a131428d85170a1a130c12d85e700e61a44434885110ea218c9d7886e8d431a84004835113f60d8468146a18a3609ea19ccb2f14ca2e749aa8af484f70ce418284c509860d4413d86a104b6179c039869110a220bc43a42f186a20bc43c642979916269a13dc339060a131426183510a1e1a8413d85e70d224c1414b893284f7130c26283050672143c350835104f609f42f387810d224c14463914f052e20b445089631e2e229a48ac96113b91a8619c8305098a130c35089490bcd1a8626184c5060a0ce427783610bce1a4445988df06ce138a2f3c27b04fa021219cc009067227ec19c800906a2179c8a789df122a20b478b8f5b0919179e0048a208b2b13ac14b43398a1e250a182c68d0b2a1b1c2f383050c1a1bc47f98339091e1a843174305860a1654688c0090a36284a1adc35b159d179e2ca8d110de2183428d8305098a18bc438844b0bcd34461828009172e2d342ca83511a2634445df4d138cd613b4369882d1eb6284c53f877d25a22c343678ace99db0d9c4d243058b2a13140048ced060a27ec30686f10c5e21a42df4d118a1a1652681d14f105a3d6c4ef89a525a226e267cc361156933b628d8594999b2d1453b877d16091b3e1bf87e88d274b44820940a8b2b1b3c8f286cf0a16165434989fd13a6278c1b4900d107e25dc1b089ae94130da41b789948d271b3c8f28a090d260c14367845b0d9216543468351092a231c4ec8a1106d218ec335855b0aaa2c6c5078281189d2826182859514291b3e2ca8693199a1b3c4f989f506a2305c21c89e28d9f1a4c2ca8ccd0d9e28141a8914f105a3c5c67689e712c2282433e94be99db52dc80646cf8d261654666835119da1b3c678c43913d133b660b843909d240cc41f80a919d70dbc4cb4ccd999a27f2104c35119d608244fa878d93e6026c14b89d28d9f026c50f42f186a20bc436789e713ae453c4b08369105a1e3450446cf8c0a026c36789d685e312b41784ceb8b2a27f42ca8693199b333421c89f0999b) (q (ReplayFast.packedGroup 6 0xee00a803900ba02940de84690d660b34037804d0082013c028806900d600ec61c8567012618b42a894fb104a10745f68bf6859b01740de80a5089a198416681470cbe0b2c11a8ce28cbf113405285e522aa098a2b3c5670456087c64845679992087464f42cd837a029422685e5059a098a234c1bd014a194c32589830d7906f6052805d0ca6192c35b814d0d7208ec234927f019e308c03a8781002a0ed42b08563251e06f2234c44d031e0294234829d00ba1adc11d80cf07f201c42a48cd108fa30bca3a8c4688d3029402e844d0d6e1ae48aa8f69002a0ed42b08ce7251e2a7a052c05d014a113435b8c60814b11340528c72889b1134548400989820022226c05d0ca6192c2268549001211a44c180cf0d7a18b48d9446980ba152400484690d6654048d88015076a194c32f86590ac2192c1b08dc888d3491c226c05d0a920fe415ec00919a1017602e8c2c815b1c7c946405d952201740c18e7a80bb2a44056801518da0f9472c8c1900ba05ec66e929b24da4a9c1938c6b18fe440c61940ad815a3acc02e817b2a3102b6329864b0d76260c02e817b014b029465c405d80ba0612052c39b19cd017672d844d002a0ed42b08563014a260c12d8fe71a6e41f468f80ad00ba396462a8469173502b6056851718d1017602e801500720ed43898cff0e1a20943968c8917c24b7c5f240a59cb623545f386b50ac6159c75c829d063e0af491c907d0e42005401c871319fe1c344ae80a5002a0ed45f48c8917c22fdc4268bfa97cf017462c80c117cd235672d86530ac2158c32586bb20be30bc65c823f1cde41e461b843900e200ec6348cff0e26194c32586bb047e158c2b3820f18ee3ae414e88d524993ad6290837d0a3d3ace067816a824312940904eaf83664502226c44d185b2f64616823913065402226c44d1d5e05dc73d4eaf9d6a1bd47598eaf031e0d8475cc5e524f2097a75ac5e50ca6192c35d89831d5e063c737825e9d5f1134329864b0a9a05ec35d89832a3111362f2844d17b230b44c1823904bd113622686f51d5e3ace06791aa9d5f3a5c93f9500889b3a5c0a286530ac2158c32586bb20be08fc83c844d0a72062c751c2bf289d3a5e29c818699ff33fc00a4e7ba4fe3372737c36124d139b6235906e9cb74a4494c4e59802a0ed49324cad847232b263bc221043631da62ec3e9263d30e661c8c5d025630ca61cc129026a30e2720c1b3214938e62538a32856f149415b852683eb510413290d91f9a07d271ac9c706d6267a718c42f016938b60668f78881b009400d8023049e103267fc3df07ca33fa713d41d26c5389610f8c409c4302f48ca4e19836648821d9c3b31d6239d41368d7c8a7f37bc7488ed31d7e14fc6c74e1787c20f9477e4cb58b2632d2707ca7504e62f22215c0c90855382e0698c70885710ac7054e0d898a130c04245b38b66475229bc3690a6d382e1f684509c0f0df43b74e0387e64be26ffc07b20f5370e14183111b8537de797908e9be73f242e5915e8b7b0dd47519472877f19d42de83be8fe317bc3f84dd1968e37445834d23875e0f6a58bc6830d0e2c5a600c68718010f3634c93ef25c20f3469141f7878e20d40fb88329637156c58d4df1a9024f5a6edc6771bb53796891858a9bb7314c35f46978c261a2c34b4dd9827e474a29bc36f0a6d371622a8dd889ab18ec1b484d51e523ee46e2442384da108a6ecc2850ce63d7a3c8c7911915375e33a86ba9b4b16cc6d290ae9bab07cca794dd18efa29e2418c55910611fee3358669165507de3fd87c503ed373e40a937e9b8b3fbc9d241f783ee3f0a6e1c68703fe0dac7e08fc2972b2ce45ca4dbd8c264dea6d7c6570d7d16161e385849b5711547064da98cda50f2650c66b194136967de91d49b370a1c65f4d978d1619d49084d958d0e0a1c40f487986ce21e26c9c97f1dbd14fe05e853e9b07195c35e4d7b8c9a195435e4d6f868a02e46b84d6583a6323a6aecc29220a27ea14fc4ef053d05be21f82f506d605bc3954d5b9a161392075c0eb24e901e6040807908a1353e1aa8359135535169c68eaf071e389a6a1c08b0122346a69ec0cd1edd34ce2da8cb49a5b1a3c55940b187ee4392013c0b1004e4c8a695c3e707be3c12351c6af0d46199254cca991c7234f47164d298d3e1aac09f92f09a4f43a4755838f1d6134969db80df2461347e31686f69a273cfc915914485b30b6466b4d118436088472c43378cda0a1419b4d0388e236f2460c8c11c4a35bc7188dcf0a7e385a56dcf0d1bde120c784480988b21004913408f8cda19ac55b408d811e02344044ab38cee4812460c8c1018602ec6bd48c19c4a02f46b7482f8cd619a43368ab2835f2a440d742dda00a4f0489a41af835e3b340d7947105b9192633594d285bb0b7441786f70c9227fc774818f214a379c2418ee5084e149a16ec1af1d9a06bca38882f0dee149c16e835506b2230456d89ab22020e12460c2dd085e10741c388c125050b7616e8eec9a0307ac0394c53864e314a67dc327064a3192642c64d0caa1aea632c44b088a0212572c15d03152b8e125802e95b7394c1c78ef895332a641c6838b1c352a6671783971c3d2306296838f1ded20be41784390a4d20bea3881af835e147c2168ff483f71a3c4b841af83f620bc46081af1c823bb437b90630c4e18b44638ea713ba) (ReplayFast.packedGroup 6 0x111c89141c9888e07241af824d04c643cc8094be5a0260d7c1268be504c530f6312827e98670a640af906a980f0d7c126915705723f34131901317cb08d4312927a97a309349ee4b9991ce249c4818c0712452e5e0048b50972b11b425c4b938122034c3a6874f0e461cdc3a1872d255e203c0a980f105ea1a1c6e24b8b865a3dfa5b0c0d905be040a594c2df187a4b5a578cab305124372558c50d01351db630181ff0ed9214e27789f68ef300d401b877910a5297e6ba82db1ac527d61f9943e9223130404c457d845e31b22bdc91117c912162f693450af911c6069847101e511fe242847f1bd9120678384811bd515be2b78b290af62e64a0189f48af72d84650856f165227d45588a5f0c0e15ec1268f3515e20d64340922496c327d42b7935b1651166e8358f1f1e4115be2b78af10b362e64340828714be17661aa915c8b370d542b785d9172e297c2cd948f172515be2ec8b9717a22ac414489f50ade16845b0837f063e4f847d9809896c315bc2d08bd11562176437b8dde8adf27d42b7851d0a2a2e545c5456f8ade2f441b08ab08adf2e645e88ab1063e17645cb856f04e6297a2b7cbd115620a2416581df0bb22e5c1b4857b19023f4440a86310f5615bc8228b928bb34cd45cc86f10bb227d249bcddf223a44042e091e68bb30d5499a8b990c1a15ec49b941b0a2a2bc45c58b590a3a2e4c5b08a5f0ab2100430485d8859f051c2db82ce88471a0c2114bd1850a15ec1ab91ed105a3d6c6458a5e856f13cc15b48fb8d1a23ea5cacb610af618cc52f47919eb63c5c320c355296118ce1aa82450c8218cc31b93d10f21166e52f8af10b362e52382c5190a060834287851b0e0a30cc5e88b79172e10041b4902e97a30da4a258bd129362e4a619c51b0a06143c28c820d0e0a2efc5dd8bd186d2526441f870306aa19a4a6947058e0a2efc1b49499107e1c0c5df8b8b0c930d5432447058e0a512c1b48bd129362d825e8c40106d240bc49b8e568e0b0cac3828b7905e22b3c84e900c8e0b1c141b4909d29311c16554840106d240bc558420d8a36140c3828ad10a1e14645e08b7b15024b443c987dd041a2e62382c5030a36143c28c8b7b17822a041aa87051dd620c45eb933317a12ffe1aa820d05a21f7c2e690372051207631b833082470c441ac866d1e320e7c2e38bfe81cb048c0728c328e2f13ac3eb45899e5e1c0c7f08c8a821b0a248808ddf021a499a0f4c1e9183d108e1e3855b08b2100440e85890e2e1ee42118f6098e7156c3418dab1035133e2758355200e133a23cc459200a12bc27493c108f131be1808e38985b0a346164a3ba36a28ea636cfb120c131ae142866d06ae44b43ca47798cda0d5c3ca82850ef131a60d9903e98c3179c8094a3b8a6e28ea571c24f15c5316620a85bc98ab139c7a3809a988f04b4069880f08da460a621d0a5030923161b288c4987f19ac3348b9c98731a3c33b8be523dd30de1e3904c8dcb0d643724c338ffa48547c94c2f86c63eda51dca3b06ca2932616c1e905952a8e1aa8359154530965108eeb134d308e33689ae983f1a3468486648bab0da41a985d4918b0d544624c198d061612605c68d0cee1afc15888fa881b310c3e54015802a1032310c0150c412fee00a8dd88d4700543514bf9802a34a25fbc0151ce52fb600a8d2c956700545594be9802a48c25f3c0151a49045600a8114860b00541824be5802a4bc25f0c0151d312f6600a8f569737005473e4b43802a425258bc015222d222e00a888a9257005449548bf802a22fa49cc01512711cce00a8732957b0054a344a91802a463246ec01511b9260e00a8bf89303005478148fb802a4ea246ac0152911213600a8b42900700547fa4095802a0252390c0151ef91c4e00a8f828ccb005464d4661802a469232fc01526410b0e00a82c285cf005417342c5802a0b1232cc01522f5128e00a84a28ca7005464a464b802a47722f6c0151f41179600a8f988bc700547c345db802a3e322dec0150bd9165600a86648ad717fc5f945678ee252622b1c3a707951586401932c8aaf4bcca41454fa0ee529a2a5c289061113562fc94ad185111a63359426889b193c6d7433786ae0cda1a6c6070b790be61aa84d481270ba4049405d8d920172166c62b1bc909761aa943483970d542ca41bd8cfe2c5a0b5c3e51a5505a62a991f8814b0ba447d4093845e428202ec4f31b8100ee17c86fe802f033c1fc8e4c802b178c00a83b50836024c00b8051009e013401d86610ac2158c0bf805d0d6e1acc95181811f26226460f88d311ae22dc637856b1579017601d817f0cc201740de85e500ba198401d8175069a024c00b817f0a9601ac026806d00de194c2ed9519229a45bc0b490e708fa410c41d83290a6e0a746129475187d024e548803b03020294049801700de072ca8c862d246a147468f40a58126155c01d40939522194c32586bb007617940c0898304c1005e01d85e5014a033400b814b07f202148b680a52a31005e049803b019a00541da82cd002e2f644c083fb1815005e226803b019a05ac166803b1a7a005c04980a504ba49fc0c6444d8076194c32586bb123a1afa166c5450075024e01d80a50cc20b3401d854f1a7a05d40bf8092859b05fc0decf932535024e32986590125029601d8015076a178c8434093834206748f8405d8302)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x344c22c87270e4a1c8c343873b0e8a1d340a981bf07ae1e641438e9d0a6a0e641898e750fce3ec473040e1825202ec169837f045a467439c841d047d01fe08580a71bc203647158129014a0d8c0fe8295012202ec23e850f0a36146417d9301229651e439c874502a60cac1c1830301c21004304810b19761c2c349865900fd1c2e3dc87bf1fca3cbc422940b25a22ada181c10b014e3784715847d05f602ec39b874d03fa4ffc72a937906051a4e43f94630ff1029e0d980a583fa0a540a880a7021632ec75881b704da39d49108c6f01b602920fec295012236c406a81fd1bc21a4c395874302a606cc3854693821638ac6d8812f277e0a740fe8de1052a06cc085803f1d624884136813f1cea0bcc19441fd9b6203540858e2b025e00d40a88295012202ec02180a7196e04040db836303fa1d343a787530e461cdc3a1872d01560bec11681530c121a1c5c9828700220914657877e83fb36c406a810b1c5604bc14a8091017606fc40287270e8e02ac0a9815503fa1ce439692df0d264efa0fec295048a18240a880a7021604040db836301aa38ac0978035012202ec02182fb045a1a1c1438799145e1cc40088fc70efe1dac1cc9258802311f420e81f903fa407400883dd078a0e94448c3d31d7520160858e2b1b6204bc43f872f0e764b7c9df82fb045a12bc14e831108fa0b4c75e8e9d029a11d426547e788fa1d6443f8037100a1c4419884b10f1e3af43e29053090e0f7c75b47bb9d7a462c75d923710310296052920909423cac2ca4691827e4bf229ac2db04590f5e0a2803f06510cb60a28fc48607060c75e89351d7d0a560858e2b052a2ca439242d9a516351a116c129228d042e64d8de1032e06840d18dfb1afa3ac4048810b1cea0b7c11687270e4a1cec3a292951b622e2c0be8eaa845b06840d18eb1021639d46be826d0f06351a085c10b1d7a013c01f83f91e25042e085847d193637842418ebb025a065c6fd81a31d6206846be803f10fe109c1f680d90346065c1168faf05a653540818739047f1d1428f84cd1e7d08b6016825107ae40fc1058a3a839b0734107410b993637840cb8dfb01b2042c75e85af047e1ce2085cc9b1bc2065c6fd80d903463ac40d08d7d037200fc43f8cbb095a052c1fc80cd010a48cc73a826d05be229444e87bb1112042c29a850f092e1464247872b06064004a788ab30e7e1f9c4508891061e0a0434888850ece1ddc3ea832d05ea32941544195a0b635f201fc03f1936301a01fcd29007e06b46fd403f99fe00fc041887f045a06547158c9b1bc20b640bf84950862414c20d4195845a00fc187887f0372065216cc87f1b6246c423e8009199251d2116c03f061e08b46f08c9b1c3108b601f8ebd1a5638ac594803f1a5638ac06c80450272085c39c82d919ae3ac416d81b51cea35f4119822d01763b0473083e9006e1c32695c0d9047e1ce416c8d2a847f25746a391a1047d34ae0d18eb09a5300fc187922099ff33fc64d803f061e386267fcebb180e38ac67f8dfb1bc234a417d8739165325745944d299bc221fc23e848323623af267fc03f061e4ab2603cc07032e37ea603c1a11afa378401f80d903463ac416c82bd980e1ce211fc1a11af906568d8807f8012395201fce9d032a38ac03d808300fe33d473a8047047e3b046a3803f057a06b46fd8cff07d20f9c1f18ebd1d6e3aec692c4950f6533fe10b861699cf351c0458e611d564a3438e87190eb21d0c8d7913c857b38ac09481b31bc100fe0ca8e2b1a8e08dc730803700f6020c03f8cf51cea073c11f82171d6200fc6be82bd0362378215ec21700f6020c03f8cf5047e08dc7308e75039e00dc0ca8e2b1a8e3ac401f8d7d017e3b0409482bd1d7a4b1439e8b6119bb06ac6fd42bd810621fc15e8d2696534a346a3403f817e39d40238ec1011209b496b87270ec6475c10182d305be16048cc8de1007e3af4333c13728d5065603d808300fe33d473a8b29032606546be86671a8d2ca603d808300fe33d473a8dfb000a05f46d88d470116326c6f081a1034635f475880b9165131de64d8de101b2034c63b8dfa99930a8c7554cb98012439a64fc13d23ed326e0ce813d192b21fc8fb4c9189260b12644c3fb21c921fe29c887e9903020c10b83d3074a426263bc1711b6121fe29e887e8e3737ec38d8d46980f25748d08d4690ff3af46a385451c5604dc29580bf0e3606fc6fd874f202e257463b471b9d7e04dc296871a8f67109c7de43eb9d7e351c09b852d017e06fc3a787b31d6e0fac6f087fd214a1a6c2508c068f670f94235887e87d704dc6a380bf037e1d443e690571d761d3439183eb0752320423e8fbd257610743d94c81826e351c05f81bf0e9e25743a6873722fe16ba63fcd471d7a04dc75f852d017e06fc3a7895d202e4c346be4c77a34235f2636c1ad18d91e1e3c3874c98db0fe429e84cb0012349a62cc46d0add30ce05f8d46980f32ec3fe8ab31ef52f961f283e11d6e3aec1d4857285ef32ec09b8135025204bc75e8e9d1bc236c43fe80db214a0bdc1758647092616522edc1a71a4d00961af8d1d180e2f944018025049a47140ad8c330bb6072463690130d96105c62c818f229a05a4823862d013650bc6df8ed31dda0a8c4d74c6da02630cc07f814526f2020491a923b0c5a1b0a0e4c35f1866404c0e4938301fe) (ReplayFast.packedGroup 6 0x1fa053c04f009a358c52f80f902a6029c0568d5e814f346c01980f900a2362c01081071ae235bc05383e307be36446c49185263a35cc2b4807301ad029e07c804f009a35d46b1812b014e03641cc8d6702ee3612083c0f9009e013452f8d63025601ac0be81711b0a359c6a180d9020e1ce43a283971716001c6c385452085054e14e801f02a635cc07c804f009a297c6ba821d1ac604ac0288d8b0952346c01981951abe224c151873d1b0a096c00380c120b231041ef8d9103fb4c1c6c44195853a513a0a9c0f9009a358c15282a11abe36140be81771ae2346c2488d66821746146c440f980a2362c0268d6309063634037806b1201035e0278d75009a358c034806d14be035c6af944f053a4ae43ac871d1242038613f800681af0a94056d131112502ae10b821b000e033c315827e814f087416d8c70814b11bc03fc6b91b1900fe023904a80233cac0c24007807e3af4053807f000e38ac64d8de1007e3af405384831d76109c0038e2b1a8e05d46fd808b1936378401f8ebd014e120c75d847d014a36c463b812d002221fc2908fbd099a521c0aa858f01e5029e0528db1000e38ac01f8ebd1936378443f880f188e1ce475f817512ba1cb43a281811bf63aac6a3808b195e2e2c74e8eb106e20652052c87f000e38ac008814323ed01fe0038e2b1936378423e84831d760fb43d98431083500fe0038e2b0296004464a4007807e37ec0dc80a52496001c03f8de0800f001c75e81b9014e395443f803f1bf602940bc8db10d62349c6a380bf002232ec71884dd1afa458c055841d0686179429040a7807e37ec0bd80a5800e3af41fc8ebf014a00447188d7d014e36c46a38089007e37ec96e8de1017e028438e872f09de0bd2055c08901421c7439d86290701029e01f8dfb000e3af40dc887f197605dc06e8e550c8e334424b848f0d722f62052c03f1bf6001c75e83f91a8e02fc00882f710fe32ec0df80a51b62051c0bb8d27014e37848c786a6814f051c95f92d3213e2e6a052c011007e37ec75f80071d7a0fe40dc80ef031e02946f0800925a502961a88d47017e035c00882f7037e1d3c396874d0e6e00fc6fd80071d7a21fc65b810101a64bb43c3810324e203c4239814d0d0e0a0c74e92ab0c8a0e4c19e90370666276203fc0071d7a004465d80a6807f001c75e801110fe32ec6a3807f028e00a46f080ab007e132a03fcd47000e3af40528de100fe0fe40038ebd10fe00fc668407f9d3a36c46a38c33014a3784945871d00fe1cec11640a582a2001c75e81b910fe050405280ab800e3c3a053c1410d4a1ac42bd88d509262a42052c4cb0012061203fd24f0e3900fe06c801105ee11f41ea4029828e42943fe80db1ef63e742498ab2800f00fc0038029280900fe03f8007005206e40c784dd000e36c425680a5014e378401f917c814f00a42ed40a5802221fc23e91150a42378421384831d75001e0088007015637ea003c0290372001c72a80292711001e6a380a5005200440dc8e55014e378406c80e10656001c056874881c33aac0088d4e815705e41f540a781b603e2052c0291a4d01fe01481b91ca900a66a380bf005237ec045801110fe1c6c0c18db101aa01fc96f872b0e6a1c8c39b87430fa6055426680a508fa148420e842f228a35f2052c01105ee12ec0828be51bc101fe256803f8832521a014c87f02f605dc75f8db10a5a3162008c0111afa33740858e2b1a8e4734014810b002235f40da92208053042c7158d47017e1ce43a780291bc204a40088d7d007e06fc0d581b51bf63ac4693822d01160b4c1b292011efe20143a34029802206c46be4011802237ec0d68029002237ec0858e2b244205346364029802237ec0858e2b18fe06b40bd8d26802300a433b80a71bc203640858e2b0252054405281fd052a024405d8043007e21fc03f87470e921cec39482fb045a02ac23e82d301c23a740a282c1057e398401b80111cea4cbc10987bb070616e426540e1883a0b4c23e810b007e0c3c16d8e551cea0b1c7d78e61005a0c2c1ee83c5112101fe014829d0216029c6f080d91c5604a4052836303fa024405d80431e7e054c266832b00fe06fc070914b228a467423e868708b21c9c16982870eb20e0c376823f1d3a39541cc8313058e1f9c730423f8cee32ec2f6829d007e0b0415a8e61057a1652070c10b1c56029c6f080bb052a03640488153048a0cac79f84cd005219dc14e80a506c607f465d860901c23a7416082b5057e3984755832f047e0b4c1c186ed0a3617b42ca82d905f61a1c673877e85b300fc39f875d057b44f473a9273042508fe6f0810b1c5608b439c895d05b1038614a860900520a740538de101b2042c052836303fa38ac18783991caa0b1c8b591bf048a0b6c74d902880ff0a540538de101b202440a982450052042c7158129014a0d8c0fe80bb00861d343a987230e6e02ac17d822d0c120a1c18186870c123a743bf82c1002200dc7304029852a08fc304887f021638ac05280a71bc201fc07080d906c607f404880bb007e428c74e802902a60af41814029821638ac094803f0e8e1d243a2873b0e9e0bec29a81bf1cea3ebc7d880291cc24de418584b11d790c0e11682870a6a0e647e3908128e508fe43f810b1c5602940538de100fe038406c812906c607f414a80910176010c8a59145233a)) (q (ReplayFast.packedGroup 6 0x125e4bc85e512d613ac2d9862500d601a4036806f0b76125c228462580a2013c99486a1131516ce314864511be25e44c784190be225248f088350c4a1fcc87785b30b4251ec4c5464592f217944b584eb0cda18942d9898b0c52263c20c94510be217dc41a87f30c3616848ea46298c4a18a420c91d48c5316ec31245b3883216ca312c9790bca25ac27589850be642f441a882d0fe6403c4a4940b125a10e44c7949108e51796035806900da01bc43e84f312f2143c4ab89490bb741543f645b989fa21f22c7d0b512cd15b628b851b10c5152e028804f009a3c2c4158483041115064598369111914d62ac855b12f90f56027804d07a913c64ee94e911c512ee95c91751949127e148883a820f097481187171219006e00d802117de041a24bc51910f911ce028804f125a262c30990ec880b10144c744238b424762202c96b182625221f5d0b512450f5e4aa84af12890f5618f854a879b14947fb852286e30144027860b266d038630c806900da09cc07043459f121b521a1c4010c6e190c267433da7ae2642199c18b28ce063a197d47d0da50c4e9e0900486170d542f893d90da218dc6f88c8a8613092c2de43038b7a093c97342f78d0a09cc3f7876d1f9217346e742d98d12443404c86c0859f10142de42bd88b2156c6d442b98ce64fa2151c5a30fe10a86306872084230d541ac8d4f054222ec1a882110a26042a150c4f106a207145724211847e0d44279840904220a563129440847f0d5445d4211904605746a741fd8aea16520cac7fd031905f692e91a70d7505de1228422821750fc1f99193246a515422141078d361d544c040f98012302a06bd4cd0da102b605689d910e2267c06b80f91422041c08589b502fa1bc40bb417d815a27644cf80d701f22844083810b136a21c40a981779426523c72b8a0e82a719dc34486c70ede0e0418f82891bbe44042e0864b0bca0c2416784ca82170d542b78871050a442c3c7903727d620e44ff8e4914262d642868b671562283c4188a04820f267c056836713b103e64cf80ad13b20d9c06b8611133e02b44ec887101f226d408388351cae52cc5074107933e035c30880f9136a1b1c2b780ad13b221c47b583611cae041c5078a05013615642f98457294a27a47c2824f0496042c4e383d1050e27fc3438cbe82170c7c87e8c9703be34141e641078ade19ac4388e57287e283c1da893b0be645842b640f9815a2764438934b09c617cc04d805d141d035e05689d9133e285406b89b5050a0d5c1a640d7942a267c2b7866b015a2764641865d138e17cc1b0831f0512411450740ad81f20d7c06b91c510e202b4509860d057243d206bc56f01f221c41af80ad14262d6450785f30c1a19ac06b810b0fba20dc36b83591d0e26d207cca15020e03e450941078b36059c5028a150ade13b41af8167140a058c2b78871216a27fc0838359136a09340f48262820f059c5028a1f19e102b607c8a150ade19ac43880d728a220b480780ad0216449a056c619138e041c1b1899f245e02b44da410b82a2059c87d8a04820f271c71a899f245e42ec4da40f9a84a186436c86f701f2271c2f8856f0cd621c40839451106a1fcc4cf937f0b42377c012410781ae0d4454940f9942a15bc335887106da42fc9a0835101af139c766809a815b09341af8a1306c621c433b9069278e3f7c0a88163013628148098e8704c607a44cf89ff191a285437486890c2202647c78e8f0d7502ae07190cc814f128c7ff40a58aee2c845fb40a381b6047c24f8c9080ff028c6c2807f014e35fc035806d014a0b4c10840a5814636140268d6302fa357c0c08d8f00de10fc2368d8d0a8232e203fc0a31b0a029c6bf8d71068a01fc7518d5e80ff01346b180d3006a04a405282d3087e4f04081829d00fe1cf2052c035014e35fc0288d8b009e35d40268d6300d601b4194829d01e251d439884831c4a363435c8d90814702ac6b880a502e2359c6a18d1b014e35fc0278d75015a0a7416080a31ae502b6a2780a5814e35fc0288d8b009e35d40268d6300d6007c6af82a71ae6029405693071b22160c7e2859d06b2235a056c02100de0f046af804d1ac6013c6ba82a71ae6029c6bf82b306a219e2052c0ab1ae202b414e80a4815b01346b1804f1aea0a9c6b980ad113102960288d8b1b120f7c0268d63024e03c439587350f5a1f4c0528d8d090611bc25d40a580a2362c0268d63024e034c2a991c300a2362c1ef80a71afe013c6ba80a520aa364423e85830ac502b66c4804d1ac6049c06980a71afe01446c58569020e23fc07940ab809e35d40268d63025202b406b8d731132346c1a2944f1abe03e4085821f01563642085c0511b1636241ef804d1ac6029c6bf91bd020f02948ea40f980a2362c0278d75095215dc6c8821f07c6209206bc0d71abe02b4a2740d7809e35d402682a71ac502b61a2829d009a358c0568d5f01e21cc43968035025201446c5804f1aea12a47128d9101ae35cc07c870d009e02ac6ba40f980a2362c01083df0215035e14e804d1ac602b46af80f10e621d6c027913d1ae902b614e80a71afe013c6ba82c11ae60d1468d913d0eb21aa203fc04d1ac6049c0538d7f00a2362c0278d75003e38946c8807f0d7208646c68d7308de07f203fc04f1aea01446c5804d1ac6049c7128d91014e35fc254901d07c2) (ReplayFast.packedGroup 6 0x740208f43107e1c0c00f8545083a11f436c852910d2007c009866b088e514c7d5887a8083007c21b804f00820072027c01f09f213f443140219e761b6a00fc01f003a013c0348021065609740b5866d21560a1408388f8804301a400f806d009e0074009806f11ae22ec45b80210d9601ac1b68ffd11a641d42dd906b049a23b420a830480df007400f804f011a07cc034866d06b2048c47188f90bfe19f4035843911ce305c91288ef0b96143c90788ea80d701a4027801f003a1b6437b823e80d301a4028806f118e03b40354123803a1a041b681230fd60c4414183590cda210441f877720ca1c0c8a982ad05ca420c897878b0442073c84d41f380a22334479866d06b20db49a08975118e25cc4528b6f20ce1fd2046c04f003a023442c836d024609c48098860811b007c42b404f803e1a3c0f9804f11760cd442b404f8d1e013c0f9827f003a1b6417c8335121e02341b843cd88fe12021b8cff9107e1c0c8978906866b0de424f42f983e6004c96d886084ff277424f837910ed07ce027801f003a07cc12e827f12e625b40e589530a1e258a13fc01d003e013c12e82850cda0cac0b5810684bb00844a188d683e7007c195816b003a215c336828510ee041e33e933a809f01a4028804f00de4cdc46380ed8c261142010c8cd09de230a00fc021003e03b429b801c81db041c076836104c201a40368c3c81db041c00f801d03e601ac07641f383e61a0414385d9114a41dc277889483e723cc0e5872111dd041e00f801d0db2013c02583610a6e0e0c08388e311120d5476f8e811b02347c1348e9e820f0074340801f0486178429b806b01da0d541438f5922ba17fc45540ed803a539c27889dd1ffa205c9cf891280d7014402790ec803f4d64009c013003e01ac0b3930480d701ac00f94e7002501ae00e815104b901061f58926803f054400e801f0a0e05740ad85030082097448688091205007e00f801280830974484401f83e621bc2768868802703b400984fd03e5004e076853902a20074009886f0a0e056c2818927121a252c1b48f31003d004e076853d0a72150c0a8801d00d601a4036806f0082004c36585b310d613fc43194d10fba446400dc051009a12ac1b1836d00362162020c0ed0a72150c28381ad02b6140c00e8041003a0da477c40ed84fe056c0ae8151003a0cd4076825d121903b617c80ed0fae041c48d87eb13ba0dc4471433592b60be4487427f82a2007436c804f03e621bc1e688770fae408a0f9c151003a059c12e8860811b0dbc2a0404192062a84484401f803a013c89288c906c20d544589077066a3a0c4af84bb03e6399a00ec01d0a86007c00e8051009e09fc020862d0c4e10e4496808d202622cc48f836706aa138c46f88d106c226146ac883109e625aa046c01f12c9010600f827f12f2007c4c785f70be20f5c020898507aa5242020c5f10bee156c00f884b00a2013c020804b23aa252420c84ef212e34ec41a8837011a1fcc383861f0c3614bc44f85a50b4e12dc83643d7803e263c2f885a10c360f564098703212e252213fc06900a201bc4c58473118e1074228401f803a007c37986f100d2012c036806f08a21074375851d10a209fc43d886104e60d9c6a091631af1007e00e801f0de201a4037845106831854401401f8a86007600e8341003d08fe036806b0652013c11f898711fa236c4578359062207fc1af8e76847f01b4035832901c20d7c442888906b208fa1a0c4470a122144070887a847f013c0268de71d0a0b6c763416b86b208fa010c68f07a9007e00e806b00d201b40378447086e24b42dc8404803b01a403784970d8e1614273801d08a218342798417083216f41219075003e146c437859f00d201bc22890750a6a00844a08923127a42f430084010be63fc2010c06900de114483a8021003e1a242b68051009a502c3ea87dd201e12b441b87e3095614cc35d923b000e0e6c8824021804224a200fc76f0b3e41542908eb528322e6400f802192b625bc662856e803f007c0108cc50faa12bc4a74021925e250449e890711d211643418d9a803f014449989631296249c2578c08803b10e428885170c2a16142cf86c7003a008420b84190a3a415423285bd02d61b1c00e801f0d12313c33a86ef068211342bf82e705660a6a0b5d05500de0144027806d0b8a05ac4ba83d71056261a0b5d05502d625cc4a6862512dd05ae435804b00fe01440268fd7006602e48d0871d02d6258c4a082099cc63d3a0b5c051009e013436282091056152c0b585a7263d16162ed85850a3602b22c2c59f0bb625cc4a685e51252161425685ad0c8d161602885db129a167c4b985e512520f1c78486830c5216842c284010c8f256c322c515015918a60288f070d8e00742b786890d86321423682c51b7517962ed85e48c4b168c2a545e58a3a02b22edc59f0bb6179482a892f09de3c3425b86250a3a21aa312c0511e123c341f0804f1d22254c3508849009601fc034804100de114491d8619000e02f4134821b236d17962cf806900de145c28684510a3621bc4b48051009e218c4348877198a1a842dd88748bb711f42ed847d20aa16cc4b4851510d116ce028804d15b5125e4bc85b31292125c2ed8956892f25242d989790bca25ac275804f00da01bc3128497130a42f4416900f281624b47fb84390b89))) (q (q (ReplayFast.packedGroup 6 0xbcc7bd8c9322ee038a030c05318be04a461d812f184204d465e813719b604945ee80a280a7031402980591876049c0b88c2080b30644055405380a632f409c81310256336c61090491875014e0298bf080ab156c2ac85aa80a7313402c8c210266336c35c8ce101aa0154029806100be157c2ae855b0ab2022c37d88010b550166062805900aa014c092855f0aba2fc40458113092630ec06c80970e320282249cbf10ffa036c5fa8199199e303482791f3194d044e02c805f01c61d6438e811281c7157c2ac80e2818b016402f855f0ab60b4c0628cdb026604b409c8c21187632f40b882f3189a324c102876112ba044a071c29d0582038a089d28b17e103160628c3b024e308402c805500a6157c2ae8171189a2fc406c808b012e1c6494540e383ca31f2062c0c5023207145f540c585a60154029805f0abe15742ad80c5181a044c06880e301b63134610809102621bec65e876105e60814649411385a6018402f812517ba157c2ae855b2446472c7ce847d0926336455983cb0f6a1d9c10285e4818b018402f812517ba15742ad80c50226488c8e58f9d08fa124c66c8ab307961ed43b385dd0bcb324c1798cbd1ef604c461045dd8abe156c10282d3015e008c7d145db84e62de22ecc40108b2133a1d0c6310c6e484c40840d781ae2e7a18bc31703760e8223dc46d05e900f601e8447007a10e406b84ed297a115c416900f08f63d6c2ac85f30bb2009463a8b248bb320b480788352816009462b8b4e88f72544556403d807a11ec0128b5a88f717bc23d803d1c9220d43f980250b8b4f5c1d1447b807a0094552403d8ad2035c86785f309da0d5436b882d1eb6171401e858f291e2a0427683550ad2433c2f986d7007a11ec41b8707291e3d3c28c8a6e88f717cc23d948f1502330452d447b970233045eb403d89da0d5436b882d1eb6403c41987c3038a13d421b847b01de061c0a8803d272e0a14556447b89da115c23d83b508360ffc78e45c581ae13b4612403da74200f206bc02516622adc33885f306ae0a14533836701ad16e618893e28b670d7c9ab4441888211ca274c4eb19950e8e2748a4b0b8a291451f83a3105a16e21d1c5b3148226542ec8f17201e17145228a3f09de13a452585b314820e8c5268da72046245451e44e98b6629044ca84e90bb3143c52144e98746293427485b3148226542f88fed0a3228f2274c5b31482171452289950a1e290c2748a3e8b670e8c52685c5148a19fc2d98a4b0be2406c41f870323c228fa2d9c9950b8a29141d18a4d0b663c945218513147e28f4a0b85b88b6719b433485b28b8b26541d185c51482293451f90b509fa290a2e2c437147a26542238a4b0be2143c5218cc3147d16fe1ac8a928b7344bca5585b394464ccc52343a3874628f428e899487470e8c522850913290e8e2d98a43147e502c3ee88370746425c52543a38b66290c51f940b0fba20dc295841d0ede1bc42dc85210b7e231c1d185b5092a3e0436145bf947e1bc42958153225e288a2dcc5b3148628fc378940b0fb21f14a0c851b013e290460289dc8b6714544ca45ad84964e2a2d3c5ed0cc206122d2c0850b3d0c6e18d81ef001d167e34d8ab28b1f4fc456a458ba86629da2c4c085189d03fe2f680fe8b0b0d7419a456d83be3ea442e93648a83231c34585b50cee31e435e849523623d7419387808a735064443815285f315b42c28b2706aa0be45c7854105f22e3c2c4876b0b0a2c9c1aa882d1eb614e45c886f10ede0d8c21c8a5d16be0914968877d0c1219445578aef2832054a2c4c585164e0d5438185418f162e34172854117210be62c282f88aff0d542c445398b0a2c9c1aa85390afd16162a589f28aff197452e456d8ada111c5c7456d83920be65938a5d0be20d9ca47934b171a06dc55741c985f207222a5c24d1f3e009229cc5f30a7115063c58539971a06dc5578025164e0a141a68a5c821304a467e81088a6f05041eb45358c0e52a2298c273000d14a62f693fe860704dc890401380260c0a085c01302150096009802489f3004c57144f18026307a25dc01318c107a600981e8802f004c00b44b78026376a259c0131239127e0098e0c859b004c16644978026356a240c013289911fe0098cfa88e7004c62941af802606ba232c01318c90456009811488a3004c2df44078026179a202c01316950fae0098c3087af004c671423d802608f203ac01300e90f560098c0e86e3004c79b436d80263c5219fc0131e250cd60098ecc85f3004c50b42e580262d62156c0131d2509fe0098e8a84a7004c129425d80263a1a11fc013067d07b600981ec80ef004c03b41f3802630d20e7c0131ecd06de0098e5680bb004c02e416b80263472091c0131a31041e009858a81db004c68540e1802633ca046c0131fc502160098d0880ff004c451406f80261d5a036c0130bb901ae0098cf680d3004c41140518026101a027c0131f2d00be009802e809b004c042404b8bae133a020c2731331007e25981bb0a6100761b383651461006e30685bc8027004c00f8041003624bc00e804b009a151443584fd036e141c4a58363124a1814a4d401b803e00742a1853d0a0614e427f84f710d221bc4318401205e13b4687801a8083010400f84fd003a111c027858f1289013e00f8543009601fc29e8051009a03846018fd68083) (ReplayFast.packedGroup 6 0x1f2c029804302f2337c296906e80b7008c61d80450abe157402d40438f4200e40118c3b008a157c2ae846b19be05e4021405b81b2016c04b40958f4200e404a80af19b611bc0308c20815f052c3d4876701761e843d687e1004630ec2ad8559019a0fe42a9804d21ce085c23e85ab03b2338466c84b321ca02ba05dc0231876156c1f283e707be336c6708cd90296033464484b3015f3ddc051cc93197a232c63e40958f2e1cd40118c3b012a0bd461040958f4200e4030c023187601142af855d02e2010e5f88c4d0116036404b4023808604f40118cd500c2156c0ce81210ffa44cc49f8cd9184211f466d83e10ac61ebc07140438046335401c855f0aba317c04a80a3184206c40d981a9181a333c62680430176024406a84670df61c941b392ae8147025462f802319aa01845ee855b01b628cc23e8499036206cc0d48e390942129466d8c0d199e313466c83e5017602442b1879f0e4e3d9496b8ca719263dec162857c812b317c03087fd1842008c66a855b012a336c1f2846f01c61e843cb87ad0e6a4b7c9a38c4d01a23d448f5847d0ac6336204ac06117ba028c7d1402380464b6466d405b81162fc2011c05b194e008c62f8095026204fc057403b8aba156c1f0803a826301843fe883d030902560118c5f00b6329c0d98094823f00cc5f84113875210a43e4859303ae0eb42de40af873a32f204ac395199d008e1f9805b194e0184029855f0aba04f473c8059019a085c6268095219a1ff401180d1184200d40898cbd07d633d46708c9307d2011c0578c0d017a024441341139842008c2ad85590226338411c8c8918fa324c152857904d202bc60641139842313407388010e5a450c088409580c201646268217027a016c653855f0ab6066c0cc8ccf181a02f413592af0e4e1d8c3d88203192608c40588cbd01ce338202dc0610abe156c1f980cf01ee32f404a8c5f027a39e40839251042e08d46708c9318fa016c66d80e70ffe20043af8f71040a079416b8c21199e066c3fe405b827a01845ee805b023e028e32f8ce4812b03dc65e8061012a28cc610811319b614dc34e8217046a31340518c7c8227018404a8a331842014c089841919be11b45f880bf1b3d025607b8cbd00b6336c04a81138a5a044620c8cde80b7050429b8107042e08d4670805b18f903de11d8206812b0fcc07b847d0222044c1f48ce1020e043c04a411380a612f204acc2100a62f7403183e119b20ea4214811318fa07947b8874f286e02546064113875210a420a8abc82231f443f080e7059a338207bc47d019e014c09d8481020e013465e8ce1042e08d463e805b19b603161f4856101cd000e01a846d172a41cc3e587cf00061cb480e831501ed028e4c481e480b700dc2ad85590146044c02d87b480c303146498131027e018410f821b19c2041c653406180c233540988111046e07f4653820787e6033c03841fd8262044411b806119aa0bbc66783f31cf20e5462f411185a6157c2ad80c5192608143b08f710ab2220c63e40c79ee225742ac891917e102ae2d58ce080c304c40628c9300c2308406d811104324d1463e406180c2336c1f2813105de333c0628c9305a6014c2af855b08de038c3d487970ece1cd41028207043609b46538c0d018e42340554131818a324c0308cdb05a6157c2ad8cbd043a08143b087a3026230840fe8cd507ca038a0feccbd018a324c10e82d30abe156c10287611ee204c461081e518fa44240308cdb0ed2201c0738ce107ee15dc983802d078107962af8559054a0792098c06119b632f4169855f0ab60314649821d040a1da440380e719c22f740888cd51ef60296007868f01490446169855f0ab6031464982050ec21e8c3af804700c2336c029855d0ab200e41f286ff077611ac66f817f0321039e2ad855904560fa42d540c585fe333c1798cbd00c2336c16980530ab615640628ce104560fa42d58801100e1e8c3c4831907260e4414e8c5f194e3dec09e80cb045e308402680e307e63352071c55d0ab211bc1dd40c585fe333c1798cbd026203140888106818b03141798cbd06020bf4169805317ba157c2ac80e30b2a2acc2ba8f7b18fa308415281e51ee21e1418c40e386020bf45ee864d01ce07f40718cd907e22c420fec23307f639e40c8cc5f02e702fc5f840e380c2336c1f08049018a0bcc65e805317ba157c2ac8b17001e31f47bd803718421c341529252818b0bcc65e822318fa03145ee8227194e07442c6864d05fe0c0412a873280c32f7403080e319260bcc65e80c50456088c11380e719c231f458b8ca681c7018410e821f010f32f435c8ce080c30184610803502820b4c029855f0ab6038c6498047040a1d7c3a6808718be12640b98c0d01761bfc1ee84cb0a56014ca1b41738932021c03092eb0282062409cc3f9233d021e24c82d30abe156c0718c93040a1d840238061184200d42ae8173189a035437d80870122473c60640e385e60bfc65e8ccf02820e4407141318722329a089c49d19b2012402980a307c64c3a071cca7045e0f5a062cbdd043a08ac1118c9319c231f417e830103f902ae8c48c4c814715742ad847d093a33641f183ca80c301848248c5e80c33dec02f800f197a05041ce8ca7046a0f5a02fc2ef05e6391c7bd40538abe156c02f805318be04bc09a8129184232f461d806105a6)) (q (ReplayFast.packedGroup 6 0x199c742822505e647fc734405584da028c7424053818a014c0018c4280a7391400892d91dd214b4776852b000633a40d48f5109ba2364290852305fe10b444781148023000c72280d100a63b9400894dd1d5e380476f805501c63614073812f1b6a017c51940e7837e0f243a6826d0e463a148a282f3083a538a02ace4500060044a6e8e011d5e3b7c0688ee9026e06fc3a68723004e36140488f6525ae3aac742823b05e6485c90440278362310a008c0531dca000c00881b1004d00460298ee501ce3ba402a8e450006034425480111c82364a073ce451d8e04d40298ee5000603440a092dd1c0206fc3a6872301c636148a2841d29c64974977802b239604748018c691dbe14f4a1040e387de06c495d802b2595031e1ce800680a74b6402940a385e64c92029c0031c8a3ba409b8053027642947208a33259e06c476f8e011b0a0f241368e8505e625fa029cee907c23914024800301a20044a6e8184802336d477480112846014c76382230145014e7748db5006a391409b88bc8023391401a8ec7073a3aac09b8fad1d8e08741118e851cd2074496a8d9280073914068847d093212947748ee5026e0f840638db500223b1c0718d4d00a6000c0738eec8147028c73440e79b6a3ba41f080e70832508a073c137081a12e2029cee91c8a14b47768e311b0a10648d08ee128461c743d2805281c70314008c0c71b6a126477484a51dca0f84722847d002206a40d98e011dbe03541ca8eab01ee508c7ba40119a9a33a44958011027e031c6da803509323ba42528ee507c2391409b80d1034e421480b8edf05e63614742808925ae0e543938eab007e041c77740c7894e128467480db058a031a068c0bf1a99031e09d80db094233a4062811b0b3e3dea062c1b31b25015602a857281630f9420c8ee081570e4400340a59c8a3b1c09a80350e1a1cb437f87370282379c06980f11bce391476381350622040a051cec719d20874113822b1d0a3aac0638eee812f04ac0228223006e05c47008d4d184e025605c80879b0a01be0d08e3080cb067c0c98edf1c020b7c5b08765120901561f083e51dca0ea47704053874e0f7c1db4043846a01ba01dc3f90aa6439a011c023187600ec61080d300a6336c09885af0e72008c61d803b18421cb40298cdb0086335423d811080a700ec02980431a2e3352029c05500a63034030c1a101690156029842f1819014e2ae855f004630ec01d8c2101a6047c0228bf101121bec39c8725012e018466c805300aa203c94a8783078a0b4c47281f919263ec463e80870446038c6534055804630ec01d8c2101a6047c022805517e101860218d2519a9015605c8089024100ee5f880550086335401d806119c20f8c6928cd880c3019401d405580c200ec08f80231876011402980950ebe028c65380c10e1e1f8402a806519c101560308054814700ec0a3804319aa0fcc0118c3b0ab6005c06783d724a208d4051409580c200ec08f802318760114029855b0ab21ffc37f80bf0182317c653823d015501860218cd50076051c10b83d7194e089c1148221197a338463e857711ed00ee0218cd519b62fc408884e70086335401d8c7d00c208dc058406189ce00ec63e8109008633540118c3b17ba157c2ad8cbd01a2018467091850aee00b41d583a9057645246478cd90b2a02941f080950b221ed464987671f950186098811f00a60314073852d0ffe018462f40d1823e010c66a8023187601142af855d0056034406e9185189a3384045870101cd04260218cd517ba085c0588cbd0456089c10e8ce1194e324c063d18500562c5a058c145268a037498d818a8077010c66a83f3007608841118ca7197a033c240403b807614b462f8171027a313201dc13100a600ec67083e9018a32f4996811f008633541f9802318760114029901d20b202dc2408ca68077047c0218cd5004630ec022855f0aba156c0638cbd0076317c066814302e202c46268c9301b2022c9de88ca807704c408f804319aa008c61d804500a62f7405f803b0212336416982db0226324a063c04319aa0fcc029814509660f540838c5f016e329c0df80c70e9d04f6098811f004630ec022855f0aba036404593ac826311f40218cd5004630ec24187b319b104862af855d204902562ae855b09060f2a02dd18b0e82016a021c043012a336c2ae855907ca0ee2057c68d099502562ac855d0086019467083e7077101963598ce480871ea43d087970ece1c8c39a804307ba018c1f283e707be336c6708cd900ca329c04a8c21015e03246068bf10f064bd4134841d19264c240168cb4812b1cdc04a40af804630ec2af855b028e0f548728cbd1f96324a04ac02318764a5407883110d7232f2032c04307be33641f38ce107ca336c3cb87350f421c8c0118c3b00a6041c3158147184211c466f8549247610ac20e8bf125ea3032021c09518be05cc01c87970086336c0118c3b008a014c03280af010e329a057c0231876011402987970072019410b804319b602bc61080bb828e0f5a057c0390f2e010c66d87a10e6e008c61d804500a602bc0328087194e02ec071c017197902ee0118c3b252a0b4c111821d18fa3e9c64940af812a0642043c2270452021a021c09518be1e5c39a80231876010c61080d308de4d1a02dc48303b1010e01c87a100b6313404a8c5f0f46) (q (ReplayFast.packedGroup 6 0x2b7a090c0211611047e08f883f0e063924547411f939230bca4c411d905a046e78b949906de28da010c021023a2c0408d850b15f62bcc33f84ef095e42dc297411d939204741b185cf15e5047608e8fb715bd008608e8adf15d2008458084eb182e53e41a88b13049a00940298f3d26b60e22010c11d15be14ac36c816700420ada08ec9c90042072c5804021804213bc579411b8cd62bca010c5130a1e2bcc5748afb0c0a19fc2578020822b049c0734113851619dc365834909b21bb42ca4111871a38fa084c6f11fb503de07b8105864e03f464e41038cee440431388ce81ef1194192828b03de0b2a07ac23b2069039e0228035176d038e2f884010bf623d476194830842107c2978533045202f41f1830281a310ec21a8472819b20cc4208f2281971f043e18f1710663c8a062c61900f102e65e5803d17b502c69f289e0815f0d1c0fa40ab82923f12052c54d0ded028e9c186f680b301643fe818e81430b048514097828a4e6a00dc6c70035021e043942e812b0e1c91440919db211b46d9408788da36e203ac0ed0cc901c61b982870d02306a037c67f08b23d0441686d50b8e172c7ec40678d12375a032ce171dfe0f7c78340638c9e360a030c5690ad9017e1b582f680ab1a6c57840138cb6004a029c25d0049010e34181f6807f00f450d4027820e0f5c3614011889a193c32b823d0d79003634680090d7d000e0018053010e01c4001c0271b0a000c6f380431b6a034c01f800d1c8a4d1c398871f261a3532006c0110a56003401f80611dca0fb402a8ee90006379c0218db501a6049c0228ce9019a38b402f847d09623ef41e9881908623b841d2860b190242641db85bd009a1e5c0a487351d8e03d4113806704aa3aaa030c0551dd2000c6f3848300bf017c01fc0551dd2010c01f400d804e361402a8ee90006379c0218db5083a01842138ee509060032030c01100aa3ba40218db50006379c25884b522f9009e00880271dca015477480031bce120c03780551dd2010c6da800300c6379a013c01100aa3ba40218db50006379c013806100c739142968eed0832508c8be406188660182013c0551dd2000c6f380431b6a034c093847d095e4ad477080f30e621e9c99183a51151004602a8ee9008636d4013801100bf000c6f3804322fa36d2013c0551dd2000c6f380431b6a034c093804508fa120c772802701e61cc403192b100bd018e0018de7008636d40698127004e03cc39a87d300aa3ba403184be804f015477480031bce120c772847d0086009ca1140558a7a015202dc49b25bd01560218055280a000c6f380431b6a034c0938e451a9a00ec23e81050e722574032805b1dbe067c058406582d2391202dc3f9019a052c02680031bce010c6da812700b6005c03f8cf508e63f140038e851cd238840328d8480b7000c6f380431b6a3b1c9168067046a02aa02ac05508fa35340018de7008636d40698127020a1ce44ae91a1202e361202ac055019a208202ac3f90996334402a8eef059a395202acec71c8a03440218db50006379c022822b00aa029477083e3012d015676380431b6a000c6f3804507ce08ac052404380aa01d40018de701b2016c02180911dc1010e02180550006379c04a8ee92316025e3d98ee4812b154c829409180aa016c0018de701b2010c04880551a9a05fc77680cd0086050c0018de7008a04b48c583e508d63b941f68427009a0254640405b8086015402d809180763ba202dc05b1b0a01bc02a405b80b601c605c8d4c80b702440018de7025a1cf439c80d900aa03340a1804500e23aac0838eef258a39a411a804d07e60fb47708ee500720e9c02d8e250df616040e68e8480e3000c6f3812d0e520154066814325ee3a146448eef07d208a45ef8d4c808701540b880031bce380406c804308fa01546a6808b1dd2000c6f385af0e72257404a80a08087130c02a81711c02028c77080390006379c0228ce91a9a237403880951d8e025c945812b1cd21c743888043044e001a051c0550146154c674805501460fd40a188e1015e123c062802b26f219dc5fb8bd9047a0992062c3f52702366433a9313039e4caa051cd4d1dd211f402a80750006379c06c808b0b5e1ce439e895d0e52028c71880b1a3423612051c055028606840d18d851dbe02e43c192d704d63a1475580cb045e0fcc919407582e23802038c3e507be3ba424a8ee480bf1ecc77040558006379c722812900aa3ba402f8e0100e214ac0689301037e11f424187511dca13d43e68eed0f6639b477040719c8a015402f8e011a9a3ba40018de719d201c423e84831dca206421383ed0d160f4c01583af058a3b1c361839d24763aaa038c0030922379a02fc0551dd2391402f81791dda14b46a680bf0006379c09480ad037e06ac3a793031b09017e72280d10a56000c6f38129202e36140df874f12ba46846a640558a7a051c67483f9099602bc24780550cb20b1202ac14700aa0fe405783330cee01d472a4055828e04e472280031bce05e4700847d05f61ce48e68d4c80a70344722403f802236d2013cfbd10521be48b892371b790046a11846d08323bb2001c003033a151464f40039c8a0344001801125b23ba42968eed0162014ca6e8eaf1c023b7c013813f026e12a46c283951d5608ec07b80cf020e01c47708eef007201549578727007e) (ReplayFast.packedGroup 6 0xa0c9e7406d801e1bda01cc0091e1a1a3406e810108fa01b406c86c30d7619dc25586f907da00e405e84811b7e021c8be40399e0203240678dff00720b4c04b88b51b7d036616680dd08fa02f60dc810129ea06b413d406d80da394c29580bd0a3248ea05ec00709663b4c0d1928080db0374080868d08fa1b0c35d84ab0df2394c0d0819700da00e609680451e223c046c78e05000e0fa401c80bd01b208a480f406d87da01b206ec0dd1ca6042c769810f0f190466043856e821f06cc6f7410b81ba042c6f78119021e413c0d994f4821703743468def021e19dc35d8e53020e001c1ca81b31df103760ce8dee81a3035443993be813b29dc33485f3243d004e009853b063e139c048869f0d561ad40a881ad08fe029469c86c70a3619840bc93f302f605640f685ad29c24e7404e86430c6e0a047b981df01ba42f42f98835105a1fcc80784d101a229dc5e48b4517562c143848b7081a343540688e0f0c3d0376010828716a62cac59b8c111691034686a82a2813b1b1c14e84e702160b0c229809d01ba13443ee8837217a03443358b84813b027426887db0fba403c3f988370fc642f4010811b1e9e23145a4411b86722924530410ba2a2531a06eca6917562ccca478ba881a342f4a288bb2813b027465f8b41178a3bac539409d8d0e1a0c58140138a76004c37b809102361492009c53b1a7a004a028c9c506ca275a009c6c70a76004c04e8be9051a0a3c028409d86c2434c20585ad0109004e1b086e70a76024404e801301a2148204ec6eb21761aac37386c701221a7c5f482b5109a0612048c5430d6e1aac34f8091013a13cc085850d0a2a0372085c3610216063a08dc43d0881042e36482bf0bda0b1422d81ae81bb1b249fe80dd057e047c270818681570c9493d409d813a151c69e409d813a17842f580ab032e01a2055c0910a2a0294364869f09b20b0c0c0862d04c90276048869f013a137c1b6409d89fa145437b86c90609024601794a108c2118c27c86c9005e145427e84df060a1bda040c0c120d900be364802f17d20a0404880ab06a21ad404086e70a1a1bcc37880ad012a037c416809d1eb6322c4cd40dfa29e1e2c02e89f6813b20b441b8f5b0e0e322c4cc8f4f015902564e989df18222752040c0b1010227f44f089bb0a8602b427784e3134d020604089d3135619ac54989df0dea02b41d1912f0ee252ba040c34d133226442ea86730c7625dc4cd8b1b107e4034a32402f8d921a7c355852909e600bc04081eb01bd020604a80810d56118435a932b287d025627984610156118c27c86ab0d3e1b24294845b0cc61ad40178095013a082c2db919101bf50fc4fa86fc813b1b245fc869f061a0e1c37484090b7902567e292fb03b900be230846309f2048c04a802f030e02742a3893080d701ac1288497069e10442098299005d02ae1af809081470e8c4d3899321562642048c6ab0122145436484f30d3e14a437980ab031e052481d826481231aac34f86c90a52037c052818d01be029437b811b04221b2435586b702ba025c051847505a613dc5fc84e105ce02c476d8db31bc6024421f40a38156028c03682648147025c06f80a28157037c364869f0d561ad408586f7014a02ac9718547090a063a055c0ab0d9213845f4410b8de6037c288810a81571a7c35580ab031a1b242f693448157037c05282370d921aac35a84db09b21b9c5f481d525c64c5489f824f01560ef415640ab81560cb40c2411b866a037c05281670dd644da06fc62308121b242de80df08c6118427c40dfa942037a074cbe70309037e37a86b701d21bc469e81af02361b2431184090b7a04e406f84d917d1037e0ed80de8273188c20485e281d3046c3648623081216f437a86ab11f6143c69e81db08b6431c06fc29b01be03a40c2411b86460c8423241038d32442485283871f35003e18f800f06c2442204ac3b108c6046a007c31f0206025400782c7063a04e204ac00f058e0c74985831f001e0b1c64b831d126e1bc434782890cee1b040d785c109760dc40e192230129003e18f8361001d07de14993c483eb0a14420883f103e1c0c2e441e5836e27da075c35509c6000c1b089b881bb062c0c780eb01b905fe336836f0b7d05c60bf817109c9076622583710c5d075e1a9831124ee40a20e7d4f101590476210841f023a1092098c5a90c3504469b98395022104ae54c812b02620e4c1ce8e9e839b18541674133825e04cc72541b188aa15ba0d5c4550cde365200ec01d07460dac56b41a786ee466a0cfd4c7088a07bc19f419b8d1e1b2433b89830af647ba0ccc6770a7106560a88068832750cc1d14087810e50bc6818efe83230da41b783a282e750cc4d241698a9a001a0a5cd77071e35e20a2c683186d038ea0580e282870d84001405980b206520a0c361063604f69cc8076827710041e3907f09ad04d62f088432566097a098c30f06a20e6454c412b953238bc1c783951d2904861ac89ae81632824058411f8cee0ac42ca411d9d8630ac9d140dd81ba0b1208dc413005d00860108b1502362c4c223812080432724010851b15f5008608f811d00422c5208ecaf30cd6047c4e4851d15d2145458085d90239047e584811b088e2c4a08dc11b162a272451b830b023b500c56f411b8236047c56f8a8f023a1e5208dcaf31392046c416864926b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2cac381949e806b19ac27785cf006a2d149998b410be652ac7fe90f1105a277433f8f1716661b844b094b4806b159c84b40278ade173c59f40198032043c192832700ed00661a8810f0cee04f40f794c7059647f416680630aa21b02008c19d01620e2c1c6838f033a043c01a8011000e1bdc0cf80191c35004601a819d021e0d4401d80590382024c00880f5004d024e087819d00310166087819d006a00ec1c5838f003238da01dc36314761fa4036403587160e3c00b819d021e071427a80191c6600d40a08ad8806b13b40a081a680330c7c51d4017833a043c1a8801706c61b2400c84f7006a0c7427e8c38806b13f4950401980321bdc1b180b11476260c08640198162040451d4017802e111c00b819d021e0d440db84f3287e10e400c85ad1c4e111414a893b0dfa00aca50810b0a4e01641e78215088a112c23f880d08a201342038240802f06740878351002e00d405286f7012213dc64b823f09fa32a418e80e4806b1b2433b8171064a0c7c445850f17f61954a504017833a043c0d58171063e4d74087819d06aa06ac0b8831f0d920d641a88de9002e00ec77b812d006a03ec15a82c50d461a2c77d89dd07d2085436482b50d463bec1608e6b1d12331c2c18106806b3bdc096831f0d9236dc01a80f10e5a024c15982c30d461a2c77d89dd1eda0fa474485830402041e77980b707da11ca049cdb706a23dcc73582a71d12024c132403b863e0c9433b86b90d4a2f642ca82c31b6e0a3473582a71f5e3a2200bc10f033a05c41a8845b020e00ec72880171a4d041e32a810f0cee1aec1938351096639440838d2682e319dc1a88c97047e068c7658399072e3944003801111f63e4c0b8803b2381068e0e186c903462b9426c8bed0705070e1c28289130643f48808ddf02064fb465641ab833a53f20d0c3810a2e01020cec19d034206ac08786f102a715040a9419d834206741aa89de834306740878355038614745918515036e2d140d08b528387043c1a8860d0d121dbc378916f035a061407e8445080e07620d7c4ef09d60be20d5c19d021e0d540db843709f6111c5918b53168a06741aa81a1998a2cba0cec10f06aa06dc3fd8355021e17c41a8819d074609cc9eb881510261eac38191e128a2139c0d581a1086e144462241ab836e001ca6390d90de6077c20d85711691068630c912322a201dc16686f30a02001404c86c2833b0d542f8819d106a1fcc2e2419d821e0d540db8b2b033a0be4a4f856f0a12274a0cec51513a5043e1aa8359021e49840ce8a9d0a12353a0cec10f24c2068455185f106aa0d640ce8a950a3a26aa087c19106aa068455185f906b206ac08741a186aa0d6408781a124c20e8c0c886070357526c37241a186aa0d640d08447153906861aa835913560d541ac81a10a3a2a520d0c19d0be60b9454f419d86aa0d640878cc10dc9065e2758fe50e0640244a8418d831e2f840c241898ab206aa0c0c3550c0e025479c882d0c621b4a0bbc4ed220903b61aa877d0c660cbc3c987dd2161037e4bb883f06ae12348158f32812b09141ba8607206101466e189dc80831dbc020404b9fca1c0c274404180f602b40768041012a148406f8053137e014402540df88fa139c2fd85f100a605dc1aa94ef022e202c1a28835105a09dc139827503761ef43f98f5b11ea0fa406f8cc110ca219c89040df8bf621b44e290d72052175c08e409589e60106076935100f602b40c0850d012202640c4804113ca278c257868708aa19ac27790971d9e3bd4683882d05aa1c52020d35101da0604048850d00f602b42f8818d00823b0c40987031c9226bc871809506aa037a0c6c5f109de425c41a88370fe61c1c761853304e206e41834189938230444e1418181da01ec05681811382271462489be830303b403d80ad00a601440c0804b82ca27444f189e7050e17c41aa866b08ae012ca2b418180f602b40b280510bf6464c03c904702ee0d5408b8edb04e20d84194830682ef274c62489d680a30d9402889d11892274a076c9cd13de27ec0768a0b17fe014c4ef40ed80f602b44fd84ef0a1a2804462809501da431a03dc5090ede01ec0bb84fb141505de03d86f3207e140428289a5143a27bc500860908020f1c0bb87b9083d05de81989fa82b32d141428ac88277180c1ab866d050a05da03dc509039201ec3798501013202d606791ac80f71bcc003807b09f61bcc81f8501016a0d8413983a31336268c4ce89910be21a0c15e40b58de644a40018d4f03e64d4a03dc6f3207e14042828509016a13ec0e4856521aa054409d815900f6033c0bdc20f07650566379850109f61424282903f21aa054409d86f30a0202641398149a35a001a09dc99b1346267409d899682730d7c85d8005015d048e1bd9384823f1aac495411b8c9e113435d8dff08ea490c1ea81c709ea0622087c2111535042e4c186530a4d04064c184fd001d036636080910d7502f605e8acb05f20d8408581010dea2f0406c8b4706aa453c4168f5b021e2c1c05e8acb063a040418d8464821f03645a3835505a63742085c0d9168e0d5405e81431595040606c8b4706aa02f456594fd028503761ae80f681b33efc05e93d5159502f614e8025017903261889153073e077c13885b2817b2d1c05e8bcb1c9220b47ad93f8817b4fe481b8839088e2f0489782f8810f) (ReplayFast.packedGroup 6 0x440958001000a38740018d2f18c624e400991f31ad606941328185027e46ea009c00500023874001812b0d6a390c63189390d5604fc5fc88d5131a0bac70980a704ce38f42ce8583134500160008395071e0014001812b002604fc65580b3023e06a47d2401380020e3c1ca80030256377435a8ea90d5604a4000838f072a34fc05f8005002606fc3a98751006632ac05980030256168435b811118ba4b1410b821f1cba39c47d481d121b2510489f8f4d26ee2f8c27c83a90d321662009c38f00060e5409580130d6e3a92009c38f00060e54095852d1d4e00ec6fc86b51d520fa4009403b872a0e3c80b8179029636b40b7846f08323a82009c129008a02fc019808b00261c7c02b901c80271cf43a4822d06ca3dfa002c001071e0e5469f80bf0066000c09586b50d6e3aa408883e9026e00146ee8045007614b475380131bf206141608d0d044a185a01dc045053a06fc45e874f044a1cb472e80f1058236b2002c001071e000c0958395064a0c7c655888b063e1a7c33b8bfb035212840744001815204ac000803b0736334c6a580030066012400280af0d6e3b6409b869f0d6a02443558edd0b4e08a41f48081011602246fe8b2d1b01012602380451d021a446f1403b800204ac01d81690316025c0c7403b81523a7c00380010256002c35b8ead0a5a351401d80491a72464c35a841923aa110a024c0a900023a7c095800b000e1adc756852d1a8a099413081d32492106483a403b8076353a005c1392861000600080111d3d0006054812b0736000c0008de3019a04a4022839b0006030c00580e101e9002e6a58e650442002a000c0a90736000c6a58cd3018619dc14e812b01c2032c73280cd000236cc06d82b50d6e3b6409b800b198e01247408ed709464822000c0c3053a04bc000800a819704ac054839b0006038433b82b30196033407ac39b058236cc0978d4b0186002a070c2290d6a3b72066c6b50d6e3b741f48ed88197334c02480471dae3a0425182f303a248e42cb8bfa801700cc14e80810e1e447c005875d1b6607841608e648153387c728812b0d6a393c11486b71c96024469880c100660b24633800504ca02a46e68045025a020404580891bea35b445f80cb015e2cb2065c2c9053a0b0408a8da28153099409586ab01221adc35a869f18ce24e4054831f05862fec22e80e0815304ac0028e1f1c9e08a46988033059202bc3488e15008e02a46d18185026622b404080891ad902a609f8c6701fd01c6008800280d7059c035401b815202b400d89e3212e20d43f985f127ae265a00dc019015202b44f7807113c613bc049801100ee27c4416850d0ede1bc480789e700063c7419d83ff003501c64f789e513c6115405480ad095e01c44f8867f01f613bc06687c5090e0f0c065949d076a41d446389eb12f627b2038c0a9003200443b786f100063ad419d82a08033274405480ad002201c44f889e30cd613bc4cb830b06ce0cbc27189ef137e00644d6407193a20da400880a9015a278c038914f13ca20b433f929c815302a44df81c913a203d44f880fb190503d605481c9070201ea054c0a901ee27c46758447015203dc4f8801113de024c07a40fb8cd6278a07bc37b00f502a622389ef0be2274405489f100f60d8c4cb948f269615fc4f589ad1026108c46840a993a20da405489e7088e27bc00884f701eb279433f846913c502a64e886d9015226b418f836101f6024c08140a992da2794049c09300e202a40e48104815303d404989e301ee13b405441058022287c27689d306d21e4406f882d135e1e2c0f240fb802203ec50f84ed13a627e41b480df0aaa07944d740fb93a2278c4f6867d0ad503de0e4807081eb13fc0384093812613dc038409380e20be4335899d088e181c0088a0b04e64042038c0ad0126026c03b882d1e2e01c4052d4af133901c605680710126026c052829100c60d8c88d40a5815a024c04d8077105a3c5c80780a50fd652bca658998814b02b4049809b00e2004436c80a501cb1bdc055c35f0005029603b882d1e2e408c3f589611395024e8f2807080ef00448a7878b13ee437c6ae9333135d01c6056801100ee20fc79787030126453c4e983690396444417c815108b6260c62a8071138101de052809b00ee02b2052c0ad1412403405284ef0a1602a64e88181132d029628589e281270044381914f13a626bc1b4897680ef1b64058806313ae06044ce40638022012c356405986ba000a01ac7df107213a2014c1670b0a0d74089402780f602b200cc6f121120662008c011004a00441a88027003200d437b8059020a1b2c80a868f063e447487e91011bbe00a41fe81f70996094c0b184f080b301640084035806a03740084059851600649fa405384fa098200cc3510022006407b802480330d440088019006a09349ac817904c202ac64e403b849a0d2c0ba8139025500660089403004e02b400c83591372048484b88350fe617c41ac833c80330044126803b02be058c1a8801903d2098a00cc0110d12199400c926b28de014a01dd359002100d60128010804f0724008401980220d440b5401782ce166a008c19d021e0d5400b80110032009c05e8b31169e40cc40981b716aa527c6628835105a2c948078f1d0bae10e45ad83a30be609cc9a6869713b9009e013803505f213ac05481b7107e)) (q (ReplayFast.packedGroup 6 0x19145eb402d89da2efc20484e7005a2d3436c86f705e2004400183610077037c567402d82ce125a015ce030835009e0128b22803b01ac67740138d121bbc30a876f00f6015c00e80130d121bbc30a876f22ca00743b78013004e2804008800314da01ec5d78515175600d481b836106be2afc9688b3a804f0074009807b04e629ac44b889b0be20044013851514d213ac0cb8c290f721f94409803b1059009e009899b003b1dbc34486ef003a009c03d85310c2a4542013c0670d1240fc0158cef0092009c00e80130dde18543b7802d00ea0f1c7838e8d095e07fc57a402b80ce0124013801d00261a2437786150ede00b403c807d00563c1c1e3808080fb133414f407980f200ae01384af00921a2437786150ede00ac1e38b6280571dbc34486ef0c2a004c00e802d1de6007400986890dde18543b7903f00f600b40158056805b40fc95e83db07b200b40418f8f02f501e60338049003a004c34486ef0c2a1dbc81f8ef700f202041e38f07257a0f646c6807d04d60522040cb710a2a27ba03cc0671dee012400e86890dde18543b7814502460d9c591407595d60dac86d40678d12004c37786150ede019a035d1b10425012634486ef0c2a1dbc009804900cf01ec69a4049804e007434486ef0c2a1dbc81f807b0092015e8a88006809309cc5d08043095e3bda021c395071a4302013c07b207e009c3b78bd30be21a24377861516ee15bc6618645177900ae30a826704d63a3409a8d8a804f004c34486ef0c2a40fc03d86c7004e139c02191a70055010e03d903f0ede1a2437785f50c2a009c021804900ae007400985e10d8e15bc22a866b09da019c1e3915b18e63bcc785846b08da0a043578efd1b76165429485ed057e49ac8808f3d0a2a0582033c6890dde185403d864516d9015e341855b0d121b1c2268fdb0d864704627856f0cee542c91e845509da015c1e38b7915522db42f88da9218e2c7a02bc4550f8e11ac2368efd1b76326404640498086004c34486ef0c2a1dbc03d84ad01322de40d8915a8087009c27380130d121bbc30a85df0ede40fc03d86c70b4201241e3802b1a6a168427386890d76321436180671e0e19dc2b784ed08da36ec04b84e502ae2efa015c3db24ba348c414802b0d860b1408c4027803a004c34486ef0c2a17d42f0876f207e01ec0138ef90086168402483c71e124af41ed925d1b1e00b4361826d26ee3a42021c6831e22469c78483c716f202642f880430fde161c573826722023f543368aa880871fdc7e48703102a42f436a88550c3a2dd41a88aa904e247ea013c0130d121bbc30a876f00f615bc22a80270b42012402b8043095a05142798bbe80871a0c344876f00f6019c35d8bcf0c9e19dc85e8cbf00862b3c1418b0c80af01ec3b786890dde1854009856f004e01242d0866b08aa02642f885a300ce48742798bba809316845bc80990b46019c5ba40278cd6007434486ef0c2a17d43b7807b0d8e009c5bc85db1fa9009e335881b0aae1fdc38190bd18e651441408bbf179e1364627401d80261a243778615207e01ec0138099003a29f452a85f10092206c3fb870300ae477c2b7405780f600743228e5e809316842d1806714f500760098027013240fc00e8057009216842d180671822298202bcc1114c5012660c8df31035007634480490746004c01380990dde185481f86c714ae015c5128677220205f435f801d17f640f477940578d06156c2f88da908aa293a024c0130d1201ec02494032885012602480270be21a2403a8515099a004c04c86ef0c2a177c2f0876f207e01ec02b84dd0696444c1a783510c9e516436a817d079a20cc51489a321d6264a02bc079103232a456d404989ce01aa013c6890dde18543b7903f00f629fc5438a59004e29dc04e84eb150605142ab86752165009e28a89a480271dbc34486ef0c2a146c2868013004e277c2f8801b13ae330c4e940278a1a146c3b7807b004e02b450584eb134a33b40754027804e143428d804586162672013c6890dde185428d8013004e00cc00d8d4f0ef217c4275804b0daa18cc3dc87e5102620b4427803ba01e038a019c0110285009e28d802680271a2437785e121ee0092005cb0b15fe2a3457c8ae7146a04ec56e4005815a13bc4fe400182560004002801300660124044838d1b8e36748cb818500ae00ec00580e6807700040958005002600cc01d80810111002e000812b000a004c0198089071a001c35b81111b8e36740698045232e012445c829d030a063c02b8169178e002c257901e811301246978e1d1b9636840608045024e000c35a8e4304522092040c38d000e1ad47148e09043e3ec4708404981020e3400386b50d6e0124714408180061ad435b8e4300930fa4088403b800a00cc009800102560b4c0c2803b071a001c62d86b50d6e22fc714811107d2012435a8e290d56316c18f8e09043e38441748fa917d24364a208f4d227e0eac27c404980ae371c8cb8d9d117201247054057a02e3452024cdc71172120c7118049016e4adc68a40499b8e01148cb8c1d1b3900ee16988b91a5e38746e58da10182049c00186b50d6e390c088822907d22f1c705846f08fa120c71d87b31c7900ce002812b00660c7c347804918c600ec00140498256000400280330d1e0c7c1c6800718b600ee35585288067099411b80a08027) (q (ReplayFast.packedGroup 6 0x41d400c40e98ede0062073c1e70031039630c904681c316c400c40db8b760062069c5b50031033637880188197189c00c40c18c46006205fc60d003102e63058018816f170c00c40b38b820062057c44b003102a621c8018814f111400c40a1950a00f453c409d94d615bc85a8a70812f17c4906409194e22954a418a6a811b07241a091512025022e27782f8811313b42b74083998615ba040c6c329c24dea03fc28503ad01f633681f480f30044808407580f65112033c0111ff50126024903e80c700442aa402d8d8e0732013c0111851008e27580628033009c016802300220064001836106be2ad459780670a062e1a033c01912da14245d2402d8a86008e01680270a36009c01180190ade2e940338b2f29e22bd4008804b107e103c53240678396008a016c01913f600b4a018074805b00645c38019165e00b403a851d00322d8c01185d90cda019c0db8c3e80eb00b401184eb00ea2ee4031836f14d901d6016802309d601d4037c01100dd01d600c8ba480cf006455a402d803215ba011c06700322e1c008802d004600640138515174a1fac41f87030f162e74532851300322d8c033802305a61b8c6d28ba080cf006417c802309ee004403a86f700060d7c00c8ba5165e42ac03340758a2a009a033c0f91569008e00c8023005a27ec00c851515ea2e944c194f1156a2cbc017c36901bd008e011802d80320be2011c01915ea008c00c8ba50a2a27ea013c01913f5008e00c86d900461bdc27e89fa804700645c380110006009c5e88022804f0044001835f00322e1c36c8b2f12da00b455a4023965e25b467c401980ce009c277866b004600444d2832f139a01dc4168f5b25a226e401780750656403c64586431306282c4a880190ca6117422f86c709f2073203ac067004e13bc03b882d1eb620cc3e287c30022008c3358a01118a44d44d2806b99164b4431e831280cf008c01384ef00d6019c03a8bcb030229da03ac02700ce008c277866b00221b4c4168f5b0a561bdc008800303962a2c968807880cf01ac03a8a7700ea0044013914f105a3d6c41987c50f86019c169806b00460cac277866b19164b4431e81590d9e0b745d540758022009c8a7882d1eb6403c41987c50f86019c1bf82d30a3a008c277866b08ae254452c8c8b25a218f455584790fd22da2033c51d00d6009c2778011229e20b4807807500ce2c1203ac011004e453c4168f5b201e14740358023065613bc335832f004e13bc6668da714b101ae28a802f805e009c008852b0dee050a017c66b004e13bc00886d3004600bc4168f5b0b1d00be01384ef0cd6004436987911059008e008802f004601ac01384ef1aba20dc383850d1e9e2802035c0230a2a00ba011c02f004e13bc335802313be2d1428e86d3164651dc4164023805e500c011402988aa4862011c02f0052054401384ef0cd6282c6ae8457106620b480789510036048c1af8023238a01ac9ac89b880d727348959219143a0f44500406788ae2544575402f804e13bc33586d3105a3c5c01780270a560392014c02709de14ac33580290dee1b4c001882d1e2e0d7c017c3a3295e2d6a014c0290a2a019a014c067004e13bc4ef89a51aba20b478b94af1442143401384ef1aba20b43358a0108aa048c0b38029139a26e490c831118a200bc625406780ce009c277866b0da620b480793de80cf282c2a58b4480af171c878402d870e066a013c02d00ae019c03a807d004e13f4008866b0da220b403594f100fe0b44591809514b101fea788011168a025453b406b802219ac368882d1e2e13fca78806b16760254536406ba16a19fc2c54027805a10dc016805709fa17cc016807d0022015c03380750cd601ac0138bc5039206dc1df8b451592056431d896d1ec22eac33e84c11792112403f8d96804f17cc2e385cd02ee328c4168b7d206206dc013406b80220da41b78a59194601aa03ec01100ae019c03e85cb09fa02f4478817680fb015c033807d09fa2f2a03ec067086e330c5c0407986c22b5203ac4fd00ea13b403c807d01022d6c46285031771020600884ed0cd6287c6418507164501f62768ae11632060451c4079802201d427680791632287c2838aea80f3004403a84ed00f22a2c50f850714b101e60ad807506d60044276935906be41ac140865700f2150c05c8ad5023607c418884f509920ca476240798d02321a03ac66b17962c14641806b83922d12033c50900af019c02b85011401015e02b806709f6282c0e489df00f60d8c008850500362694a4188310fbe286481b81b7221626e2033c057002228840499105140220b433f8f1702e5015e2768a0b04fe13b450584f71402277c02b89b912da13ec510405789da282c27d89df0cd628846418141139900b602b8645177e015c056802d0a3a2de46d387dd0022441a02bc057169a00b45eb818114fd015e02b8bbf0022019c5eb86f700060d7456788a7039e2c32033c02d00ae2efc0089105105a403c033802d002602b469c8da716f1019e1be80ac80770044055402d89da2efc02b803b005a13b45df8b4d00ce2ebc286943880cf00ec60a8b0c80af4f1c012403b807600b437586f6807713b45df802d06c600ec5d780ad0a2a0de45eb8b4d002225b40018361159d00ee28691e513062f5c01d8b4c8093184481082ed26f900b62768bbf005a) (ReplayFast.packedGroup 6 0x15e0028033137a4e7c002803300ae37544ee4057800a00cc020805f0745012600280330126275433f86d9008200444e9866b0162509a020c005006601044f0804701262752023c047105a3c5c002867f0325011e08c80ad000a0044022d14f13a501060198119024500ce008835d0006150c00880dd011a468c02c401388060342002c0050a86004a002c0330026001402091a3008e011405e4047815a072c275807713fa20b422b900f12a204a200ac4eb00ee27f44168457201e254400d8015008e00fc0878588808f00545598085049603e2022c07b012601b2019c0050066011406680128067004c37980ad008e00cc024801b0802264433684cf08ae2662024c517002600cc37980ad133608244cc404780261bac02083610ca60c7496091ee80670c2c0664013800a004c008800306c200cc4c8830b018500ce002803300821a54008800306c2004c03a8363008e19b4142805713361164061809929a620d4419882d1ed643847ad89a30662012412189a100c202d412f40c38232028e054852080af138c9a584eb0be204ca023c9b3133a4d2c2f985f1140e02fc08340138022000c1b08033000a004c1b180470066004400983630a0202b428b801b068600d481b8331191626642e68cc2808f14044d9899d1562138a019c04700ae00cc008811906d2135202bc047000a00440018361005e049c4d94047800a283409a801100060d84008805680670014019807b13760a1400880ad141a13ac023407b815a0da40e580df1365015e4dd8285008f437c4168f5b052d001602380051c9220b47ad92d100ae269c4b680931335015e0208695008e0014724882d1eb617c4142866d053a1b2400880572152423c0a8824309f613cc01690c5018a0394326805d81fe061a02bce49105a3d6c96888350fe617c4288801b1d860d8c03d80ad0a1a266c0218998800b011c002805706c603a202bc4fb015a02fc142866d081213cc090805d00d2090c0a88337214e17cc4294005808e0a14336832b023202a415b80b102a200bc00290a6808f010402380570146030c4dd801101520adc4c881511ea9030e00880bf01f614444c889b700360914304878b0c7e20b41ff8f5b09e606549d840a39306003a02bc119008f011c06184fb01aa20fc3818649135d011e02380ad09de0c2c4cc404780820044614882d1eb603cc05185d30bfa264402b8363103a011a079ceeb0186264206ac32b137631ec7e7867f09ee26c2061c01106c2150c00140a3802230a441a87f30be24f5c0088c29105a3d6c41a87f30be2028c02386370cd219ac198899104860d8490189f6814701041b1899100af1b244c18361063a30e2023c047132202b40088c2910661f0c0208361223a03bc89a8998808f01044c88983133500a60088f5b2052091c12485d30b9a3c9c409879b0ef60a1c1b283111ea60c5c04391531aa60e7c06180d5044205543a3874b0e921cbc3ac877301e6078c13c80290262459c80e804705c1010600880410256028c19780571322010409583651e4e1e6c05180110da620b47ad9029048620cc3bb85b881470cac1c080a300ae01ec05684ef135e028c273812b00823c9c3cd828706ca00441888f53037203a42f88c6b215203bc0a88186814704ac020801121f2028c5018f6308aa27f2051c0410256004487c8057065604bc00d850b141a04d419780a2826b13b44fe412f80820d94095801121f20a1c09784f7000a429c0a891e2825f0104095801121f228345ff89fc8083015c4d48041139e25b404989c280830cac02089c3025e02fc0d0412f8616264a020c05713520104724882d1eb64b444c94041865602fc0978381008104be282847d065614440668ec880af04ac1958011053a19dc09789c100ae1b1c09a86d3106620b43e187c5201e04dc4e2813d1386520c00d86150a0a02b4816913508f206e407783610cf6063209ec12f138204dc4e28457002204ac02b81350da620b480789510277145c00d4137802204ac0978057026a1b4c4168f5b0cee04dc4e18b430502322c4c94137826e02b4008812b025e015c09a86d310661f0c4e0813996ae527209bc4fb00ad04d64e0813509de13ec0564057825e2704095832b00224a844e78093138619fca1380570267046405640578cfe13bc02b8f44825f04ac00890f9026604dc50689fd09da04ba09bc1330256004419581350da620b47ad90290486174c1b0838101d200441308271022d04d6008809b0de6050a099c12b026600441b080031e4e204c33b850d0d12033404c80d90b4223d4288801a826704ac00890f906c2000c2a18005025f0cbc4d3412d8cd6308a095c12d025618dc318801106564a8499c80310cd62662096c66b0cda19a400889c113ee26bc07d8dd513f22ce44cc412b8cd627f2091c0cd024504a6054801a824f13b44d740199c0e0062046c619011902d630c80b480571864015412382a6006206ec0dd0031014e02980188203040400c400f801e0062090c2a1003104260848018823f07ec00c411b8c3253f208cc4470031045630c8704802b005400c41138c420062088cd330031043e6808018821b119400c410ba6660062083c4050031027e04f801880e701cc00c4105918e0062081c62f003103ee172801881f31c4c00c40f78c32454207ac961003103c64b8801881d7)))) (q (q (ReplayFast.packedGroup 6 0x46c405d800b830e061412b8074800f01140208521035a06d40d9800b007e0004066809f016e0114020852100d202fc363810d2476006435c8147030e061403a825900020334022801d0082148403480070f6e031c9208e7f1a9209a46014019800202dc0868125008a48ec05780cd013e469c059801d1ac201042908069017e1b1c00c80750832345401590a3030a348412c8047000e385c68891b70e1a209426387a31aaa46e46a840479a2a001c0328d11104a355a015c0010212053c6b2818304c900660928187009e006429f852d2525006646080c71da1002e00080fb019a00fc0228041000a006428e8069035a009ca188001013e0074005802b0092061c07780468093002c01584e70ade01244628a6a809315bca24800b005650c43be878f0f261f740248951230d01265d381891775011e143804714d628ac5388a7b0d0e19b422c85590e2a1dd40434047848a011c13782e303fe443a023cacd0cda01fa015cb3507462a740288b1e804f0d8400080690d120334022818501fa029c26580af096d00060008004802f19d45a84001804e000401580bd008e005c53385f10c66152c59840478056000401380bd1826005a013c011008e152c00b80110be218d4013920b0cd601241b0856f0a8601c2024c5f10cda19ac54b8633144d009e335802b05f1005e0158017004e0004008802b002e02f4023c03b1525010e53a803113b900ee2a58190804f19ac17c40178a96005c000802727b6005c0008027061610dc5924027832217e400b81c5002217c421b802704e209cc01b8f950486098412f836103be28943368dd3050a42b441981510eee517474b40278322009c2fc85f127ae01e4408863123e9009e2fc80110be200dc03c83a10c3d005e00080110be2468c02a8017004e13ac36a88350fe600dc01d827323b20d8400385a104b6010c0c88022808700f48c88b54804f005c0008027006f152c1d14027802201541b0835f153a05fc5a740178002005c08a80891dd629ac0378a80802f009c00b8519002217c427586d5105a3d6c8078833039600048d180550056011c43c803714de2a2481385d7211e0284533804329e6096c00340479dd628b201bc66d050a21e4a6d8a6e804f000402e40178002004402a83610002005c55481cb1559005e00080111ba60a144168f5b1916296c0e58a5480030044046851d0002005c013850915522c7c6e98285105a3d6c6458a54804f005c000808d005600440138037105a3d6c0228ac3167e0a146458a70806f39242848ac2804f142400b85f10105005e000802b002217c400b85fb004e20d4419882d0f7a1fcc3bb900f1d864f5c13b804709d6502c4a880970802134c32181bb073a108408e805b006e0aa444040478a36011a013c1af004d011e0238001011a00ac2f88ab916664eec53440478056011a00bc51b0092023428e802b002e00442f884eb0daa20b480780770ba2045a03bc4eb204e3c745ae40498a360004046851d005609cc00880170746294451284590cda0a1401a8a4f099e40dc02190c280030234015836100e21bcc00081af036e31142b784ed1776523c72f400186c20044015851d00e21bcc2f886d5106a1fcc9eb80f700221b54416900f0de6146c3758091000206e4024405d80220d8402a402ba87e0fcc20484f30d92057427e94a10a26193432a86fd005603140db805c8077023429591a3007501d620b85bc80d302fc066868922dd01862f4824f0496169202fc31f0cee233c02cc31f0512003c6168111122d015e204806880ab468c001404b8e06012c8a782f880934834045880a808f304417c40458a120012020c515000900fe1bf8004805b1474002401b8a96001200bcb1d0616294a00ac0e111a100160168005003600fc00a804713a9005600a8041002d00fe00a8041005a046400289e102ce02a415b401b802a0104002809313c2006ca1d89ce8037010404989a7002200b408c80ad13fa453c41c879d10661ddc00d89bb000a2784096836b01910056020801b025a00b408c80ad000a00440b2807710661f0c3bb804513c226ec4fe80bd007e1b2c0758073076a077ca4e91531406273c3468291002901160168119015a059403b882d1e2e006c0968093295e266c79280a4807f010400d803f017901060168119015a001400880fb0082276c4e9878b09de20b4807804513ae369c09d80a2808b00443c588370e0e00142868f4f13a90106008802d019a02aa016c02d011a046c008800306be00b600d80051356392441a87f30be24f5c00283a2803700140198041009227840168653063e006c05686f31222470200dc033000a004400d88130e06011200dc005006600b418f804913c21b1c02085f10cee015c4ed805904e64dfc76185a100364f848c882d9013216dc02a4059800a00cc1d14057800a00cc1d180110f1600b402085f126fe4d342d0805f27c100b600880050066015c4ed878b106a1fcc02085f1005a4dfc1d1402d80220014019805713b61e2c41b8707105a403c41a87f30f7a01244f086890082216c42f86770b42168c4ee861126224dec02c80ad00be03646b489d70c1e13ac071802d0035017e33b8041000a00cc02489e113ba1844988937b00b202b441b8707105a403c41a87f30f7a216c42f80990a1a518404d80e313ad01663798911246d) (ReplayFast.packedGroup 6 0x1c009806d001a00440078009229e20cc3e1866b09de04e40038009002600340378015287601da00ac011001e453c4168f5b25a201c2006c0070012004c042801b003a0044006800f229e20b47ad88330f8a1f0c33584ef05a601d4032913500d6019a009c0050002006c009802d010a000c0038009001e13bc3358011229e20cc3e1806308ae005401e800d105a3d6c3bb801f01d601cc1da81df08ee12b400b830f05560074032401fa9e201449688086802b19dc18f93e1172e12b49da910880270044004802d010a0034003800500b2146402b4009801200c40168015008a006c01f8011001e06bc86f882d1eb6004a00ac0090062017c0034013a5a20052004c00500120574001800b8002030401b400980020024008800f010a06bc86f882d201e520c054803a801311f4003800300da0112003c00500020024008800f000e13bc335914f10661f0c3e2800b00b612bc22a9135293a0ed4075802100260a749e0800109161224045807c802700f45ab80848017001c004800b0a960004008800f229e20cc3bb87c3105a19ac277807b0026231422a949d00aa30041da80eb00a1004e0008f5b0022003c037807722a60d9431c90a725a2077c0148073007a013a005c011001e001c33584ef0012002c0198077065e01c2005c00f09de231400784ef0022453c41987c30cd652741da9135053a20dc383882d201e50fc0078085204e3b5400f8012800f0004004800f00f200c4003800b09ce06bc2898585011a00ec01f8105002a1c24015400b8002002c334810b0081002e03c8011006600fc1978014800f00040088007008a002c8a981df00e601fa005c00700221dd43bb8f5b10661b442e68025205200fa004c01d0036003c01681af010a0044004800d00f2002c01f400d97fa003a005c0ed17fe0052004c011007601a4032866b065e019a001c003000a52840008003000a143c364846108c6137c00584f90225000e00e8001006a009c002801b001e0044001805d0012003408f81af105e1b4c41680191e2e3d6c011900d0c822c7201ac001004e006c0078011000600d402e868d001203c401c808f06ee0d8402140398002003c0088003006a017400480e7000a02e406981af0072105c1848080806b009c007808f0002003c00881af004e006c1bb82f9229e20b478b8ff9006a03d404f40358a9e2c0a013c001006a021400d800f0022000c030801d00ba002408f8049007a001c03f8401004e0142030c001006a00140068047803a017201ac0850036007402e80010022000c004868d01e20d8401a803d00a100d6000801100060d84004868d01e20224000800f002213ac00180090d1a03c402386d3105a403c01a90372052175c78e807e801732140058d7a80a700041b0806100a5023e00c802280c7000406540438086023c7fc80630b9a20fc5628df71681010e0088bc30be6010a047c67d0bfe004422780632275023628989472941017e002805980020a2418f8119122e01841b080531f16127c02f40478cd219b4023404980b200f4024408b87860412044c03d0041001e003808e810f001c050406d800e01b2042c0070179020e00381a680ff001c06b403d800e00f203ec007037901ee003890a80f3001c57b4077800e2cf203ac00716d501c60038a6e80df001c5604069800e2bb2033c00714b501960038b2480bb001c28f405b800e2bf202cc00716e5015e0038aac80ab001c5524051800e2d52027c007176901260038b7e808f001c5694045800e2ada020c007173d00fe0038b308077001c5b24031800e2e22015c007174500560038a66801f0004015800f002a001401880b902ba00de27980568063001c0088bd5006e277401885f3179a143c0db8bad12da2b3201bc00717aa0dbc3038011006e1b7442088470eee1e740b694f1159a2c2c65080c8806f001c5ea86810dbe2c2a00ac005000e0004015800f14fa006ca1083a3006e28ac5408015020229ec6598a34806f001c06f8a80801f0014003800f150219f4000854b006e508431d80631ff229ec03e810b1455003e015800f005b143c002400f801e00ac2898004801f0014003802b0002152ca10800f005a2d3c5d88ad1050a4b443c782b90add00b633e86030dba21042a5855b1942019c2e594a108a6207c0168285166a483c58f402d9576483c554400f8a96004400780630ade19ac01d90f9005900ee0858b48801f001c2a58b4f17622dec384800f161d00ae01d802b000200fc002400d8cee0c7c6ef800d00b100fe106803f008a17fc020933e808b00fc538856f0022328c5f98a550cfa010607a8a7c807f004432e8181012a17cc36684e70eea15bc276895917762b0c03980db0cea07c41df828503be0cfc65882af061e03bc5cb818e8077001c002803700362d3ca108b3f0c0e526c2b7402b800200ac01d801b170500ee003800100560cac0089421013a00ec29a80df107e2b0c819856e8077181c32e82450be63d64016c10b001e0082015c56f000e2f042768bb100362d3c4628b0f001e2b44540942109c5001e00080070a360012013c457099d007600080a8803300ec002400b800205341fc800a800f001c074400b8232132a003c007000a06b40134007805a00040668045017e0104363852100d206b40038103019e029c00c86c30902002a00cc0010206)) (q (ReplayFast.packedGroup 2 0x130c029831b00990026002800b0a1e00240088007001e0da40e58013002a2a9c806804b107d00560008007001e072c00580f5158e19f42ff8f4505f1004e003802f0013001c00780110012023c00e8b1d0c0a004c41f80190dc1004e025800e801b001c047800e8017011c004c003000a057400540078006) (q (ReplayFast.packedGroup 1 0x2c2878003000e003c0d7800d05f200448a7882d1e2e40341ad40098016143c0018007001e023c0414003801219dc0058003063e018c4678b97098a) (ReplayFast.packedGroup 0 0x10232006c00e80050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33170 : (runProg 6 (evenMask 217) (s33170,get4 s33170 0) p33170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h62 h64 h78 h86 h87 h96 h102 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u70 := (R u102 (R u86 (R u78 Z274 78) 86) 102)
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u102 (R u86 Z2789 86) 102) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s33170 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z938,(R Z5025 u15 15),Z938,Z938⟩,⟨(R u53 Z1885 53),Z6034,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),(R Z7361 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4189 u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1235,(R Z5297 u87 87),Z1235,Z1235⟩,⟨Z2193,Z6370,Z2193,Z2193⟩,⟨(R u57 Z3012 57),Z7588,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z493,Z4368,Z493,Z493⟩,⟨Z1387,Z5482,Z1387,Z1387⟩,⟨(R u111 Z2433 111),Z6646,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3325,(R Z7814 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z694 78),Z4690,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5749,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2613,Z6992,Z2613,Z2613⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3839,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R Z5053 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6129,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u104 Z2891 104),Z7426,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z4224 u87 87),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1299,Z5335,Z1299,Z1299⟩,⟨(R u111 Z2228 111),(R Z6446 u64 64),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u124 Z3086 124),Z7644,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z544,(R Z4514 u106 106),Z544,Z544⟩,⟨(R u124 Z1429 124),Z5537,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u111 Z2449 111),(R Z6740 u70 70),(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3378⟩,⟨⟨(R u111 Z740 111),(R (R Z4931 u15 15) u87 87),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5779 u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2666,Z7072,Z2666,Z2666⟩,Z3632⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z1018,(R Z5226 u87 87),Z1018,Z1018⟩,⟨(R u104 Z2066 104),Z6202,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u57 Z2927 57),Z7449,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4275 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1328,Z5389,Z1328,Z1328⟩,⟨(R u124 Z2274 124),Z6498,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3102 124),(R Z7687 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4572 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1484,Z5560,Z1484,Z1484⟩,⟨(R u111 Z2487 111),(R Z6820 u70 70),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3430⟩,⟨⟨(R u78 Z785 78),(R (R Z4956 u15 15) u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1762 u106 106),Z5822,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2709 124),(R Z7172 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4068 u15 15),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u118 118),(R (R Z5271 u87 87) u106 106),(R (R u86 (R Z1126 u70 70) 86) u118 118),(R (R u86 (R Z1126 u70 70) 86) u118 118)⟩,⟨(R u121 Z2126 121),Z6310,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),(R Z7511 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4314,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1362,Z5427,Z1362,Z1362⟩,⟨(R u111 Z2334 111),Z6561,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7747 u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4630,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5710 u106 106),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6904,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3500⟩,⟨⟨(R Z885 u22 22),(R Z4978 u15 15),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1827 4),(R Z5958 u70 70),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R Z7237 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z952,(R Z5031 u15 15),Z952,Z952⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6054,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2822 53),Z7399,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4196 u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1265 121),(R Z5306 u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2211 u47 47),Z6394,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7604 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z518 u15 15),Z4388,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1391,Z5488,Z1391,Z1391⟩,⟨(R u111 Z2437 111),Z6682,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3339,(R Z7829 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z701 78),Z4706,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5760 u106 106),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2639,(R Z7015 u64 64),Z2639,Z2639⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),(R Z5200 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u104 Z2009 104),Z6150,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2903,Z7432,Z2903,Z2903⟩⟩,⟨⟨(R Z302 u15 15),(R Z4234 u87 87),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1309,Z5366,Z1309,Z1309⟩,⟨Z2235,Z6454,Z2235,Z2235⟩,⟨(R u124 Z3090 124),Z7650,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4528,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1441 u96 96),(R Z5544 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u111 Z2453 111),(R Z6767 u70 70),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3386⟩,⟨⟨(R u111 Z744 111),(R Z4937 u15 15),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u65 Z1689 65),Z5790,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2678,(R Z7106 u64 64),Z2678,Z2678⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3938,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5230 u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6232 u64 64),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u121 Z2931 121),Z7454,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4284,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1334,Z5393,Z1334,Z1334⟩,⟨(R u124 Z2287 124),Z6526,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7701,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4588 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1496,Z5566,Z1496,Z1496⟩,⟨(R u104 Z2491 104),(R (R Z6838 u64 64) u70 70),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3446⟩,⟨⟨(R u78 Z799 78),(R Z4960 u15 15),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1787,Z5828,Z1787,Z1787⟩,⟨(R u53 Z2722 53),Z7191,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4084 u15 15) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,(R Z5277 u87 87),Z1135,Z1135⟩,⟨Z2145,Z6318,Z2145,Z2145⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z7530 u64 64),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4332 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,Z5458,Z1369,Z1369⟩,⟨Z2349,(R Z6568 u64 64),Z2349,Z2349⟩,⟨Z3246,(R Z7762 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z637,Z4646,Z637,Z637⟩,⟨(R u32 Z1557 32),Z5721,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2560,Z6934,Z2560,Z2560⟩,Z3506⟩,⟨⟨(R u86 Z895 86),(R Z5005 u15 15),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1838 4),(R Z5974 u70 70),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),(R Z7264 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z967,(R Z5037 u15 15),Z967,Z967⟩,⟨(R u117 Z1914 117),Z6074,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),Z7411,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4212 u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1274 121),Z5322,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2217,Z6406,Z2217,Z2217⟩,⟨(R u121 Z3036 121),(R Z7629 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z529,Z4398,Z529,Z529⟩,⟨(R u32 Z1395 32),Z5494,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2441 111),(R Z6710 u64 64),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3353,(R Z7851 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z732,(R (R Z4921 u15 15) u87 87),Z732,Z732⟩,⟨(R u32 Z1611 32),(R Z5767 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2648,(R Z7036 u64 64),Z2648,Z2648⟩,Z3594⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R u68 Z1004 68),(R Z5211 u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u111 Z2014 111),(R Z6168 u64 64),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2914 57),Z7439,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z329,(R Z4250 u87 87),Z329,Z329⟩,⟨Z1315,(R Z5375 u106 106),Z1315,Z1315⟩,⟨Z2247,Z6466,Z2247,Z2247⟩,⟨(R u124 Z3094 124),(R Z7659 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4558 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1469 u61 61),(R Z5550 u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6784 u70 70),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3417⟩,⟨⟨(R u111 Z749 111),(R Z4943 u15 15),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u65 Z1703 65),Z5801,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2693,(R Z7117 u64 64),Z2693,Z2693⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4056 u15 15) u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5259 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2081 104),(R Z6289 u64 64),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z2935 121),(R Z7460 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z387,Z4291,Z387,Z387⟩,⟨Z1339,Z5402,Z1339,Z1339⟩,⟨(R (R Z2318 u47 47) u61 61),Z6534,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7726 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z599,Z4602,Z599,Z599⟩,⟨Z1500,Z5572,Z1500,Z1500⟩,⟨(R u104 Z2497 104),(R (R Z6862 u64 64) u70 70),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3471⟩,⟨⟨(R u65 Z840 65),(R Z4968 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,Z5842,Z1808,Z1808⟩,⟨(R u53 Z2728 53),(R Z7201 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4096 u15 15),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1182,(R Z5285 u87 87),Z1182,Z1182⟩,⟨Z2154,Z6342,Z2154,Z2154⟩,⟨(R u57 Z2955 57),Z7568,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4342,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1374,(R Z5466 u106 106),Z1374,Z1374⟩,⟨(R u78 Z2378 78),(R Z6600 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u124 Z3295 124),(R Z7775 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u78 Z679 78),Z4654,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1564,Z5728,Z1564,Z1564⟩,⟨Z2585,(R Z6945 u64 64),Z2585,Z2585⟩,Z3543⟩,⟨⟨(R u86 Z903 86),(R Z5011 u15 15),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1854 68),(R Z5989 u70 70),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7292 u64 64),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R Z5043 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6110,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2859,(R Z7422 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z218 65),(R Z4218 u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1280 121),Z5331,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2222 111),Z6418,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z3040 121),Z7639,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z538,Z4406,Z538,Z538⟩,⟨(R Z1418 u60 60),Z5505,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u111 Z2445 111),(R Z6727 u70 70),(R u111 Z2445 111),(R u111 Z2445 111)⟩,Z3372⟩,⟨⟨Z736,(R (R (R Z4927 u15 15) u87 87) u106 106),Z736,Z736⟩,⟨(R u32 Z1618 32),(R Z5773 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2660,(R Z7052 u64 64),Z2660,Z2660⟩,Z3614⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3879,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5218 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6190,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u57 Z2920 57),Z7444,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4258,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1320,Z5382,Z1320,Z1320⟩,⟨Z2264,(R Z6490 u64 64),Z2264,Z2264⟩,⟨(R u124 Z3098 124),Z7671,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4566 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1474,Z5554,Z1474,Z1474⟩,⟨(R u111 (R u104 Z2482 104) 111),(R Z6806 u70 70),(R u111 (R u104 Z2482 104) 111),(R u111 (R u104 Z2482 104) 111)⟩,Z3424⟩,⟨⟨Z758,(R Z4948 u15 15),Z758,Z758⟩,⟨(R Z1735 u38 38),Z5813,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u124 Z2700 124),(R Z7151 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4064 u15 15),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1107 86),(R Z5264 u87 87),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u57 Z2095 57),Z6302,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),(R Z7500 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4298,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1347,(R Z5421 u106 106),Z1347,Z1347⟩,⟨(R u111 Z2322 111),Z6541,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3211,Z7736,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z627 78),Z4622,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5580,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6879 u70 70),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3491⟩,⟨⟨(R u65 Z851 65),(R Z4972 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,Z5856,Z1816,Z1816⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7226 u64 64),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4106 u15 15),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1205 u22 22),(R Z5291 u87 87),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2159,Z6354,Z2159,Z2159⟩,⟨(R u121 Z2981 121),Z7579,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4352,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1378,Z5474,Z1378,Z1378⟩,⟨(R u111 Z2429 111),Z6622,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3317,(R Z7793 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z685 78),Z4672,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1591,Z5734,Z1591,Z1591⟩,⟨Z2606,Z6973,Z2606,Z2606⟩,Z3570⟩,⟨⟨Z922,(R (R Z5016 u15 15) u106 106),Z922,Z922⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z6010 u70 70),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2808 53),Z7333,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3795,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z940,(R Z5028 u15 15),Z940,Z940⟩,⟨(R u53 Z1891 53),Z6042,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2819 53),(R Z7382 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4190 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1239 57),(R Z5299 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z6374,Z2198,Z2198⟩,⟨(R u57 Z3013 57),Z7593,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4380,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1388,Z5483,Z1388,Z1388⟩,⟨(R u111 Z2434 111),(R Z6650 u64 64),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3331,(R Z7817 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z697 78),Z4691,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5754 u106 106),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2623,Z6997,Z2623,Z2623⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3841,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R Z5194 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2003 u47 47),Z6130,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u104 Z2893 104),Z7427,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R (R (R Z253 u14 14) u22 22) u38 38),(R Z4226 u87 87),(R (R (R Z253 u14 14) u22 22) u38 38),(R (R (R Z253 u14 14) u22 22) u38 38)⟩,⟨Z1300,Z5336,Z1300,Z1300⟩,⟨Z2230,(R Z6448 u64 64),Z2230,Z2230⟩,⟨(R u124 Z3087 124),Z7645,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z545,(R Z4516 u106 106),Z545,Z545⟩,⟨(R u124 Z1430 124),Z5538,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u111 Z2450 111),(R (R Z6747 u64 64) u70 70),(R u111 Z2450 111),(R u111 Z2450 111)⟩,Z3382⟩,⟨⟨(R u111 Z741 111),(R (R Z4932 u15 15) u87 87),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5782 u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2667,Z7073,Z2667,Z2667⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R Z5227 u87 87),Z1023,Z1023⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6206,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u57 Z2928 57),Z7451,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4276 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1329,Z5390,Z1329,Z1329⟩,⟨(R u124 Z2276 124),Z6502,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3103 124),Z7688,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4574 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1485,Z5561,Z1485,Z1485⟩,⟨(R u111 (R u104 Z2488 104) 111),(R Z6821 u70 70),(R u111 (R u104 Z2488 104) 111),(R u111 (R u104 Z2488 104) 111)⟩,Z3441⟩,⟨⟨(R u78 Z786 78),(R Z4957 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1765,Z5823,Z1765,Z1765⟩,⟨(R u124 Z2710 124),Z7176,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4080 u15 15),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R u86 (R Z1127 u70 70) 86) u118 118),(R (R Z5272 u87 87) u106 106),(R (R u86 (R Z1127 u70 70) 86) u118 118),(R (R u86 (R Z1127 u70 70) 86) u118 118)⟩,⟨(R u121 Z2128 121),Z6312,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),Z7520,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4316,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1363,Z5430,Z1363,Z1363⟩,⟨(R u111 Z2336 111),Z6562,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R (R Z3237 u47 47) u61 61),Z7750,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u78 Z633 78),Z4632,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1553,(R Z5713 u106 106),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6916 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3501⟩,⟨⟨(R Z887 u22 22),(R (R Z5002 u15 15) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1828 4),(R Z5962 u70 70),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),Z7248,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,(R Z5032 u15 15),Z958,Z958⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6058,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2833 117),Z7401,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4198 u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1268 121),(R Z5309 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2212 u47 47),(R Z6398 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7611 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z519 u15 15),Z4390,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1392,Z5489,Z1392,Z1392⟩,⟨(R u111 Z2438 111),(R Z6686 u64 64),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3341,(R Z7832 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u78 (R Z702 u70 70) 78),Z4708,(R u78 (R Z702 u70 70) 78),(R u78 (R Z702 u70 70) 78)⟩,⟨(R u32 Z1607 32),(R Z5761 u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2645,(R Z7021 u64 64),Z2645,Z2645⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),(R Z5201 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 Z2010 104),Z6154,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2904 104),(R Z7433 u64 64),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4236 u87 87),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1310,Z5369,Z1310,Z1310⟩,⟨Z2239,Z6456,Z2239,Z2239⟩,⟨(R u124 Z3091 124),(R Z7651 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4550,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,(R Z5545 u106 106),Z1447,Z1447⟩,⟨Z2454,(R (R Z6778 u64 64) u70 70),Z2454,Z2454⟩,Z3412⟩,⟨⟨(R u111 Z746 111),(R Z4938 u15 15),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u65 Z1694 65),Z5792,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2690 u60 60),Z7107,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3970,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5231 u87 87),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6249,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u121 Z2932 121),Z7456,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4286,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1336,Z5396,Z1336,Z1336⟩,⟨(R Z2290 u106 106),(R Z6530 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7704 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4592,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,Z5567,Z1497,Z1497⟩,⟨Z2493,(R Z6839 u70 70),Z2493,Z2493⟩,Z3447⟩,⟨⟨(R Z809 u96 96),(R Z4961 u15 15),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1789,Z5834,Z1789,Z1789⟩,⟨(R u53 Z2724 53),Z7192,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4088 u15 15),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1137,(R Z5278 u87 87),Z1137,Z1137⟩,⟨Z2147,Z6322,Z2147,Z2147⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z7538 u64 64),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4336,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,Z5460,Z1370,Z1370⟩,⟨(R u62 Z2351 62),Z6570,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u111 Z3247 111),Z7764,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z639,Z4648,Z639,Z639⟩,⟨(R u32 Z1558 32),Z5724,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2576,Z6936,Z2576,Z2576⟩,Z3538⟩,⟨⟨(R u86 Z897 86),(R Z5006 u15 15),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1848 68),(R Z5978 u70 70),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),(R Z7277 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u87 87),(R Z5038 u15 15),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u117 Z1917 117),Z6094,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2844 117),Z7413,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4214 u87 87) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1276 121),Z5326,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2219,Z6409,Z2219,Z2219⟩,⟨(R u121 Z3037 121),(R Z7632 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z531,Z4400,Z531,Z531⟩,⟨(R u32 Z1399 32),Z5495,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u111 Z2442 111),(R Z6712 u64 64),(R u111 Z2442 111),(R u111 Z2442 111)⟩,Z3355⟩,⟨⟨Z733,(R (R Z4922 u15 15) u87 87),Z733,Z733⟩,⟨(R u32 Z1612 32),(R Z5768 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2649,Z7038,Z2649,Z2649⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3876,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5214 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u111 Z2021 111),Z6174,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2916 57),Z7440,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4252 u87 87),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1316,(R Z5376 u106 106),Z1316,Z1316⟩,⟨Z2249,Z6478,Z2249,Z2249⟩,⟨(R u124 Z3095 124),Z7660,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4560 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1470 u61 61),Z5551,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R Z6792 u64 64) u70 70),(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,Z3418⟩,⟨⟨(R u111 Z750 111),(R Z4944 u15 15),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1706,Z5803,Z1706,Z1706⟩,⟨(R u124 Z2694 124),Z7128,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4057 u15 15),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R Z5260 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2083,(R Z6290 u64 64),Z2083,Z2083⟩,⟨(R u121 Z2936 121),(R Z7485 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4292,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z5407,Z1341,Z1341⟩,⟨(R (R Z2319 u47 47) u61 61),Z6536,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7729 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4604,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1501 32),Z5573,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u104 Z2498 104),(R Z6865 u70 70),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3472⟩,⟨⟨(R u65 Z843 65),(R (R Z4969 u15 15) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1813,Z5843,Z1813,Z1813⟩,⟨(R u53 Z2729 53),Z7203,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4098 u15 15),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1191 32),(R Z5286 u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2155,(R Z6346 u64 64),Z2155,Z2155⟩,⟨(R u57 Z2956 57),Z7576,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4344,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1375,(R Z5467 u106 106),Z1375,Z1375⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6602,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R u124 Z3296 124),(R Z7781 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u78 Z681 78),Z4656,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1566,Z5731,Z1566,Z1566⟩,⟨Z2600,(R Z6958 u64 64),Z2600,Z2600⟩,Z3550⟩,⟨⟨(R u86 Z908 86),(R (R Z5013 u15 15) u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5990 u70 70),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7295,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z5046 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z6114,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7423,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4219 u87 87),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1282,Z5332,Z1282,Z1282⟩,⟨Z2223,Z6422,Z2223,Z2223⟩,⟨(R u121 Z3041 121),Z7641,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z540,Z4408,Z540,Z540⟩,⟨Z1422,(R Z5532 u106 106),Z1422,Z1422⟩,⟨(R u111 Z2446 111),(R (R Z6730 u64 64) u70 70),(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3373⟩,⟨⟨Z737,(R (R Z4928 u15 15) u87 87),Z737,Z737⟩,⟨(R u32 Z1620 32),(R Z5774 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2661,(R Z7067 u64 64),Z2661,Z2661⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5221 u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6193,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u57 Z2921 57),Z7445,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4260,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1322,Z5383,Z1322,Z1322⟩,⟨(R Z2266 u60 60),(R Z6492 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3099 124),(R Z7672 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4567 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1475,Z5555,Z1475,Z1475⟩,⟨(R u111 Z2483 111),(R Z6814 u70 70),(R u111 Z2483 111),(R u111 Z2483 111)⟩,Z3425⟩,⟨⟨(R u32 Z777 32),(R Z4951 u15 15),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1736,Z5817,Z1736,Z1736⟩,⟨(R u124 Z2703 124),(R Z7157 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4065 u15 15),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1113 86),(R Z5267 u87 87),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u121 Z2121 121),Z6304,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2940 121),Z7501,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4300,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,Z5423,Z1349,Z1349⟩,⟨(R u111 Z2323 111),Z6549,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7737,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z628 78),Z4624,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u86 Z1531 86),Z5583,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6880 u64 64) u70 70),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3493⟩,⟨⟨(R u65 Z854 65),(R Z4973 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1817,Z5859,Z1817,Z1817⟩,⟨(R u117 Z2742 117),Z7227,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4108 u15 15),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1221 86),(R Z5292 u87 87),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2161,Z6358,Z2161,Z2161⟩,⟨Z2999,Z7580,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z472 78),Z4354,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1379,Z5475,Z1379,Z1379⟩,⟨(R u111 Z2430 111),(R Z6626 u64 64),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3319,(R Z7796 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z688 78),Z4674,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1592,Z5737,Z1592,Z1592⟩,⟨(R Z2607 u118 118),Z6977,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3574⟩,⟨⟨Z926,(R (R Z5017 u15 15) u106 106),Z926,Z926⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z6022 u70 70),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2809 53),(R Z7342 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3797,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z941,(R Z5029 u15 15),Z941,Z941⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6046,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u53 Z2820 53),(R Z7394 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4192 u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1242 57),(R Z5302 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,Z6382,Z2204,Z2204⟩,⟨(R u57 Z3014 57),(R Z7596 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4382 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1389,Z5484,Z1389,Z1389⟩,⟨(R u111 Z2435 111),(R Z6652 u64 64),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3333,Z7825,Z3333,Z3333⟩⟩,⟨⟨(R u78 (R Z699 u70 70) 78),Z4692,(R u78 (R Z699 u70 70) 78),(R u78 (R Z699 u70 70) 78)⟩,⟨(R Z1602 u96 96),(R Z5755 u106 106),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2634,(R Z7000 u64 64),Z2634,Z2634⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R Z5197 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u104 Z2004 104),Z6134,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2895 104),Z7429,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R (R (R Z254 u14 14) u22 22) u38 38),(R Z4228 u87 87),(R (R (R Z254 u14 14) u22 22) u38 38),(R (R (R Z254 u14 14) u22 22) u38 38)⟩,⟨Z1302,Z5339,Z1302,Z1302⟩,⟨(R u111 Z2233 111),Z6450,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u124 Z3088 124),Z7647,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z546,Z4520,Z546,Z546⟩,⟨(R u124 Z1435 124),Z5541,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u111 Z2451 111),(R Z6752 u70 70),(R u111 Z2451 111),(R u111 Z2451 111)⟩,Z3384⟩,⟨⟨Z742,(R (R Z4933 u15 15) u87 87),Z742,Z742⟩,⟨Z1659,(R Z5785 u106 106),Z1659,Z1659⟩,⟨Z2672,(R Z7081 u64 64),Z2672,Z2672⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3885,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5228 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6226,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7452 u64 64),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z365 68),Z4278,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1330,Z5391,Z1330,Z1330⟩,⟨(R u124 Z2278 124),Z6506,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3104 124),Z7693,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4576 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1487,Z5562,Z1487,Z1487⟩,⟨(R u111 (R u104 Z2489 104) 111),(R Z6822 u70 70),(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩,Z3443⟩,⟨⟨(R u78 Z788 78),(R Z4958 u15 15),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1770,Z5824,Z1770,Z1770⟩,⟨Z2715,(R Z7187 u64 64),Z2715,Z2715⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4081 u15 15) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R u86 (R Z1128 u70 70) 86) u118 118),(R (R Z5273 u87 87) u106 106),(R (R u86 (R Z1128 u70 70) 86) u118 118),(R (R u86 (R Z1128 u70 70) 86) u118 118)⟩,⟨(R Z2131 u106 106),Z6314,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2945 121),Z7522,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4326,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1364,Z5456,Z1364,Z1364⟩,⟨Z2346,(R Z6565 u64 64),Z2346,Z2346⟩,⟨(R u111 Z3243 111),(R Z7753 u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u78 Z634 78),Z4634,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1554 32),(R Z5716 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6920,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3503⟩,⟨⟨Z888,(R Z5003 u15 15),Z888,Z888⟩,⟨(R u4 Z1833 4),(R Z5966 u70 70),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),Z7253,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u87 87),(R Z5035 u15 15),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u117 Z1909 117),Z6061,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2834 117),Z7402,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4200 u87 87),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1270 121),Z5320,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2215 u47 47),(R Z6400 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7617 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z525,Z4392,Z525,Z525⟩,⟨Z1393,Z5490,Z1393,Z1393⟩,⟨(R u111 Z2439 111),(R Z6688 u64 64),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3351,(R Z7845 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u78 (R Z703 u70 70) 78),Z4718,(R u78 (R Z703 u70 70) 78),(R u78 (R Z703 u70 70) 78)⟩,⟨(R u32 Z1608 32),(R Z5762 u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2646,(R Z7030 u64 64),Z2646,Z2646⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R Z5207 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u111 (R u104 Z2011 104) 111),Z6162,(R u111 (R u104 Z2011 104) 111),(R u111 (R u104 Z2011 104) 111)⟩,⟨(R u104 Z2905 104),Z7434,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4238 u87 87),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1311,Z5372,Z1311,Z1311⟩,⟨Z2242,Z6458,Z2242,Z2242⟩,⟨(R u124 Z3092 124),Z7655,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4552,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1450,(R Z5546 u106 106),Z1450,Z1450⟩,⟨Z2467,(R Z6781 u70 70),Z2467,Z2467⟩,Z3413⟩,⟨⟨(R u111 Z747 111),(R Z4941 u15 15),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u65 Z1698 65),Z5797,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2691 u60 60),Z7108,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4054 u15 15) u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5234 u87 87),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u104 Z2073 104),Z6253,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z2933 121),Z7457,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4288,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1337,Z5398,Z1337,Z1337⟩,⟨Z2295,(R Z6532 u64 64),Z2295,Z2295⟩,⟨(R u62 Z3175 62),(R Z7717 u64 64),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R u68 Z592 68),Z4596,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,Z5568,Z1498,Z1498⟩,⟨(R u104 Z2494 104),(R (R Z6847 u64 64) u70 70),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3469⟩,⟨⟨Z811,(R Z4962 u15 15),Z811,Z811⟩,⟨Z1803,Z5838,Z1803,Z1803⟩,⟨(R u53 Z2725 53),Z7193,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4089 u15 15),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,(R Z5281 u87 87),Z1146,Z1146⟩,⟨Z2149,Z6330,Z2149,Z2149⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7545 u64 64),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z436,Z4338,Z436,Z436⟩,⟨Z1372,Z5463,Z1372,Z1372⟩,⟨(R u62 Z2354 62),Z6582,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u111 Z3256 111),(R Z7765 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z641,Z4650,Z641,Z641⟩,⟨(R u32 Z1560 32),Z5725,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2581,Z6937,Z2581,Z2581⟩,Z3539⟩,⟨⟨Z899,(R Z5007 u15 15),Z899,Z899⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5982 u70 70),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z7286 u64 64),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u87 87),(R Z5041 u15 15),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6098 u64 64),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u117 Z2846 117),Z7414,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4216 u87 87) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1277 121),Z5329,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2220 111),Z6410,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z3038 121),Z7633,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z532,Z4402,Z532,Z532⟩,⟨(R u32 Z1405 32),Z5498,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u111 Z2443 111),(R Z6716 u70 70),(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3357⟩,⟨⟨Z734,(R (R Z4923 u15 15) u87 87),Z734,Z734⟩,⟨(R u32 Z1614 32),(R Z5769 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2658,Z7041,Z2658,Z2658⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3877,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5215 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6178,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u57 Z2917 57),Z7442,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z332 u87 87),Z4254,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1317,(R Z5378 u106 106),Z1317,Z1317⟩,⟨Z2253,Z6486,Z2253,Z2253⟩,⟨(R u124 Z3096 124),Z7665,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4562 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1471 u61 61),Z5552,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),(R Z6794 u70 70),(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,Z3420⟩,⟨⟨(R u111 Z751 111),(R Z4945 u15 15),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1712,Z5806,Z1712,Z1712⟩,⟨(R u124 Z2697 124),(R Z7136 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4058 u15 15),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u86 Z1103 86),(R Z5261 u87 87),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u57 Z2086 57),Z6294,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),Z7490,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4294,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1342,Z5414,Z1342,Z1342⟩,⟨(R Z2320 u61 61),Z6537,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7733,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4608,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5576,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2499,(R (R Z6868 u64 64) u70 70),Z2499,Z2499⟩,Z3488⟩,⟨⟨(R u65 Z845 65),(R Z4970 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z5846,Z1814,Z1814⟩,⟨(R u53 Z2732 53),Z7215,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4100 u15 15),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1200 32),(R Z5287 u87 87),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2156,(R Z6348 u64 64),Z2156,Z2156⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7577 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z464,Z4346,Z464,Z464⟩,⟨Z1376,(R Z5469 u106 106),Z1376,Z1376⟩,⟨(R u102 (R u78 Z2389 78) 102),Z6610,(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R u124 Z3307 124),Z7787,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u78 Z682 78),Z4660,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1568,Z5732,Z1568,Z1568⟩,⟨Z2601,(R Z6970 u64 64),Z2601,Z2601⟩,Z3563⟩,⟨⟨Z914,(R (R Z5014 u15 15) u106 106),Z914,Z914⟩,⟨(R u68 Z1859 68),(R Z5998 u70 70),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,Z7298,Z2806,Z2806⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R Z5047 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1977,Z6118,Z1977,Z1977⟩,⟨(R Z2881 u64 64),Z7424,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z225 u70 70),(R Z4220 u87 87),(R Z225 u70 70),(R Z225 u70 70)⟩,⟨Z1288,Z5333,Z1288,Z1288⟩,⟨Z2224,Z6430,Z2224,Z2224⟩,⟨(R u124 Z3084 124),(R Z7642 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z541,Z4418,Z541,Z541⟩,⟨Z1423,Z5534,Z1423,Z1423⟩,⟨(R u111 Z2447 111),(R Z6733 u70 70),(R u111 Z2447 111),(R u111 Z2447 111)⟩,Z3375⟩,⟨⟨(R u111 Z738 111),(R (R Z4929 u15 15) u87 87),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u32 Z1623 32),(R Z5775 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2663,Z7070,Z2663,Z2663⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5224 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 Z2062 104),Z6194,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 Z2922 57),Z7446,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4270,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1325,Z5384,Z1325,Z1325⟩,⟨(R Z2267 u60 60),Z6493,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3100 124),(R Z7681 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4568 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1476,Z5558,Z1476,Z1476⟩,⟨(R u111 (R u104 Z2485 104) 111),(R Z6818 u70 70),(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩,Z3427⟩,⟨⟨(R u32 Z778 32),(R Z4952 u15 15),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u102 Z1744 102),Z5818,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u124 Z2706 124),(R Z7166 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4066 u15 15),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R u86 Z1124 86) u118 118),(R (R Z5269 u87 87) u106 106),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R u121 Z2123 121),Z6306,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),Z7502,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4310,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,Z5424,Z1355,Z1355⟩,⟨(R u111 Z2325 111),Z6550,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7739,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),Z4626,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u78 Z1532 78),(R Z5708 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6883 u64 64) u70 70),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3495⟩,⟨⟨Z859,(R Z4974 u15 15),Z859,Z859⟩,⟨Z1818,Z5914,Z1818,Z1818⟩,⟨(R u117 Z2743 117),Z7228,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4118 u15 15),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1224 86),(R Z5293 u87 87),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2189,Z6361,Z2189,Z2189⟩,⟨(R u57 Z3010 57),Z7586,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4356,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1381,Z5480,Z1381,Z1381⟩,⟨(R u111 Z2431 111),(R Z6628 u64 64),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3321,(R Z7802 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z690 78),Z4676,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1595,Z5739,Z1595,Z1595⟩,⟨(R Z2608 u118 118),(R Z6981 u64 64),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3575⟩,⟨⟨Z928,(R (R Z5020 u15 15) u106 106),Z928,Z928⟩,⟨(R u68 Z1864 68),(R (R Z6026 u64 64) u70 70),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2810 53),Z7353,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z943,(R Z5030 u15 15),Z943,Z943⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6050,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2821 53),(R Z7397 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z175,(R Z4194 u87 87),Z175,Z175⟩,⟨(R u57 Z1248 57),(R Z5303 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u47 47),Z6386,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3015 57),Z7597,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z517,(R Z4384 u106 106),Z517,Z517⟩,⟨Z1390,Z5487,Z1390,Z1390⟩,⟨(R u111 Z2436 111),Z6673,(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨Z3337,(R Z7826 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u78 (R Z700 u70 70) 78),Z4696,(R u78 (R Z700 u70 70) 78),(R u78 (R Z700 u70 70) 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5757 u106 106),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2635,(R Z7008 u64 64),Z2635,Z2635⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R (R Z5198 u87 87) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u111 (R u104 Z2008 104) 111),Z6138,(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,⟨(R u104 Z2902 104),Z7430,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z281,(R Z4230 u87 87),Z281,Z281⟩,⟨Z1305,Z5365,Z1305,Z1305⟩,⟨(R u111 Z2234 111),Z6453,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u124 Z3089 124),Z7648,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4524,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1436 124),(R Z5543 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u111 Z2452 111),(R (R Z6763 u64 64) u70 70),(R u111 Z2452 111),(R u111 Z2452 111)⟩,Z3385⟩,⟨⟨Z743,(R (R Z4936 u15 15) u87 87),Z743,Z743⟩,⟨(R u1 Z1663 1),Z5789,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2673,(R Z7094 u64 64),Z2673,Z2673⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3886,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5229 u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6230 u64 64),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u121 Z2930 121),Z7453,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4282,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1331,Z5392,Z1331,Z1331⟩,⟨(R u124 Z2285 124),Z6518,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7696 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4586 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1495,Z5565,Z1495,Z1495⟩,⟨(R u111 Z2490 111),(R (R Z6828 u64 64) u70 70),(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3445⟩,⟨⟨(R u78 Z797 78),(R Z4959 u15 15),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1782,Z5827,Z1782,Z1782⟩,⟨(R u53 Z2721 53),Z7190,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4083 u15 15) u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1134,(R (R Z5276 u87 87) u106 106),Z1134,Z1134⟩,⟨Z2143,Z6316,Z2143,Z2143⟩,⟨Z2946,Z7527,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z428 65),Z4328,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1368,Z5457,Z1368,Z1368⟩,⟨Z2348,(R Z6566 u64 64),Z2348,Z2348⟩,⟨(R u111 Z3245 111),Z7759,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u78 Z635 78),Z4636,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1555 32),Z5718,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6931 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3505⟩,⟨⟨(R Z890 u22 22),(R Z5004 u15 15),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1834 4),(R Z5970 u70 70),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),(R Z7256 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u87 87),(R Z5036 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1913 117),Z6070,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2835 117),(R Z7410 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4210 u87 87),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1271 121),Z5321,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2216 111),Z6402,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7626 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z526,Z4396,Z526,Z526⟩,⟨Z1394,Z5493,Z1394,Z1394⟩,⟨(R u111 Z2440 111),(R Z6700 u64 64),(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3352,(R Z7848 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u78 (R Z704 u70 70) 78),Z4720,(R u78 (R Z704 u70 70) 78),(R u78 (R Z704 u70 70) 78)⟩,⟨(R u32 Z1609 32),(R Z5764 u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2647,(R Z7033 u64 64),Z2647,Z2647⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R Z5208 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u111 (R u104 Z2012 104) 111),(R Z6166 u64 64),(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,⟨(R Z2907 u118 118),Z7435,(R Z2907 u118 118),(R Z2907 u118 118)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4240 u87 87),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1313,(R Z5374 u106 106),Z1313,Z1313⟩,⟨Z2243,Z6462,Z2243,Z2243⟩,⟨(R u124 Z3093 124),Z7656,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4556 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1453,(R Z5547 u106 106),Z1453,Z1453⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),(R Z6783 u70 70),(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,Z3415⟩,⟨⟨Z748,(R (R Z4942 u15 15) u106 106),Z748,Z748⟩,⟨(R u65 Z1700 65),Z5798,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2692 u60 60),Z7109,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4055 u15 15) u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5258 u87 87) u106 106),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u104 Z2076 104),Z6262,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2934 121),Z7459,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4290,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1338,Z5399,Z1338,Z1338⟩,⟨(R (R Z2316 u47 47) u61 61),Z6533,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7723,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z595,Z4600,Z595,Z595⟩,⟨Z1499,Z5571,Z1499,Z1499⟩,⟨(R u104 Z2495 104),(R (R Z6855 u64 64) u70 70),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3470⟩,⟨⟨(R u1 Z814 1),(R Z4965 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,Z5839,Z1805,Z1805⟩,⟨(R u53 Z2726 53),Z7197,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4092 u15 15),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1151,(R Z5284 u87 87),Z1151,Z1151⟩,⟨Z2151,Z6334,Z2151,Z2151⟩,⟨(R u57 Z2954 57),Z7567,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z440,Z4340,Z440,Z440⟩,⟨Z1373,(R Z5465 u106 106),Z1373,Z1373⟩,⟨(R u62 Z2360 62),(R Z6598 u64 64),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3259,(R Z7768 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z651,Z4652,Z651,Z651⟩,⟨(R u32 Z1562 32),Z5727,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2582,Z6941,Z2582,Z2582⟩,Z3540⟩,⟨⟨(R u86 Z901 86),(R Z5008 u15 15),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1853 68),(R Z5986 u70 70),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),(R Z7289 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R Z5042 u15 15),Z970,Z970⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6100 u64 64),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2857 u87 87),Z7418,(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4217 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1279 121),(R Z5330 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2221 111),Z6414,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z3039 121),Z7634,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z535,Z4404,Z535,Z535⟩,⟨(R u32 Z1406 32),Z5502,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u111 Z2444 111),(R Z6719 u70 70),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3359⟩,⟨⟨(R u111 Z735 111),(R (R Z4926 u15 15) u87 87),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u32 Z1617 32),(R Z5770 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2659,Z7042,Z2659,Z2659⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3878,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5216 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6182,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u57 Z2918 57),(R Z7443 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z334,Z4256,Z334,Z334⟩,⟨Z1319,(R Z5381 u106 106),Z1319,Z1319⟩,⟨Z2255,(R Z6489 u64 64),Z2255,Z2255⟩,⟨(R u124 Z3097 124),(R Z7666 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4564 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1472 u61 61),Z5553,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R Z6805 u64 64) u70 70),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3422⟩,⟨⟨Z752,(R Z4946 u15 15),Z752,Z752⟩,⟨(R Z1734 u38 38),Z5810,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2699,(R Z7144 u64 64),Z2699,Z2699⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4060 u15 15),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u86 Z1104 86),(R Z5263 u87 87),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u57 Z2089 57),Z6298,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2938 121),Z7492,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4296,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1346,Z5420,Z1346,Z1346⟩,⟨(R (R Z2321 u47 47) u61 61),Z6538,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7734,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u78 Z626 78),Z4620,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u62 Z1507 62),Z5577,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u104 Z2500 104),(R (R Z6877 u64 64) u70 70),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3489⟩,⟨⟨(R u65 Z849 65),(R Z4971 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,Z5849,Z1815,Z1815⟩,⟨(R u53 Z2735 53),Z7220,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4104 u15 15),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1202 32),(R Z5288 u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2157,Z6350,Z2157,Z2157⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7578,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z466 u14 14),Z4350,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1377,(R Z5472 u106 106),Z1377,Z1377⟩,⟨(R u111 Z2428 111),Z6614,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R (R Z3314 u96 96) u126 126),(R Z7790 u64 64),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩,⟨⟨(R u78 Z684 78),Z4670,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1571,Z5733,Z1571,Z1571⟩,⟨Z2602,Z6972,Z2602,Z2602⟩,Z3566⟩,⟨⟨Z917,(R (R Z5015 u15 15) u106 106),Z917,Z917⟩,⟨(R u68 Z1860 68),(R Z6002 u70 70),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2807 53),(R Z7306 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R Z5050 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1998 u40 40) u47 47),Z6126,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7425,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4222 u87 87),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1296,Z5334,Z1296,Z1296⟩,⟨Z2225,Z6442,Z2225,Z2225⟩,⟨(R u124 Z3085 124),Z7643,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z543,Z4420,Z543,Z543⟩,⟨(R u124 Z1424 124),Z5535,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u111 Z2448 111),(R Z6736 u70 70),(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3376⟩,⟨⟨Z739,(R (R Z4930 u15 15) u87 87),Z739,Z739⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5778 u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2665,Z7071,Z2665,Z2665⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5225 u87 87) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 Z2065 104),Z6198,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u57 Z2926 57),Z7448,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4274 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1326,Z5386,Z1326,Z1326⟩,⟨(R Z2268 u60 60),Z6494,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3101 124),(R Z7684 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4570 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1479,Z5559,Z1479,Z1479⟩,⟨(R u111 Z2486 111),(R Z6819 u70 70),(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3428⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4955 u15 15),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u102 Z1750 102),Z5819,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u124 Z2707 124),(R Z7169 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4067 u15 15),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R u86 (R Z1125 u70 70) 86) u118 118),(R (R Z5270 u87 87) u106 106),(R (R u86 (R Z1125 u70 70) 86) u118 118),(R (R u86 (R Z1125 u70 70) 86) u118 118)⟩,⟨(R u121 Z2125 121),Z6309,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z7510,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4312,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z5425,Z1358,Z1358⟩,⟨(R u111 Z2332 111),Z6553,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7740 u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4628,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5709 u106 106),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6900 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3498⟩,⟨⟨Z864,(R Z4975 u15 15),Z864,Z864⟩,⟨(R u4 Z1822 4),(R Z5954 u70 70),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),Z7229,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4120 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5294 u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2191,Z6362,Z2191,Z2191⟩,⟨(R u57 Z3011 57),(R Z7587 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4366,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1384,Z5481,Z1384,Z1384⟩,⟨(R u111 Z2432 111),Z6634,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3323,(R Z7811 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z691 78),Z4678,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1598,Z5742,Z1598,Z1598⟩,⟨(R Z2611 u118 118),(R Z6991 u64 64),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3577⟩,⟨⟨Z935,(R Z5022 u15 15),Z935,Z935⟩,⟨Z1871,(R (R Z6028 u64 64) u70 70),Z1871,Z1871⟩,⟨(R u53 Z2817 53),Z7358,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33170 ok33170)
