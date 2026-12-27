import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s31204 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 8855364996966898057270) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663173) (lf 1044959920468590648) (lf 1663173) (lf 1663173)) (node (lf 17114718415) (lf 140752388145222) (lf 17114718415) (lf 17114718415))) (node (node (lf 2885787659) (lf 100064484294710) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 981897974504915022) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 990888681219162124) (lf 122610110881991) (lf 122610110881991)) (lf 17114783975)) (node (node (lf 118209782161559) (lf 1144037459715145824) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655861) (lf 8855473108646722584676) (lf 3825655861) (lf 3825655861)) (node (lf 123710025162959) (lf 1153024868632461332) (lf 123710025162959) (lf 123710025162959)) (lf 3293449)) (node (node (lf 120957017735316) (lf 1008926173902405722) (lf 120957017735316) (lf 120957017735316)) (node (lf 1441185969646010416) (lf 140752723296278) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 108203214782563297027211302) (lf 8117414159328276348964) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408193))) (node (node (node (lf 1597575) (lf 102265185058821) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 8412697182392592056374) (lf 3288670245) (lf 3288670245)) (node (lf 122609439662223) (lf 1022438074846249028) (lf 122609439662223) (lf 122609439662223)) (lf 974965)) (node (node (lf 10671497359) (lf 1008908580038639674) (lf 10671497359) (lf 10671497359)) (node (lf 33538930286629) (lf 8855464089352839921742) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 140750776483852) (lf 1777753) (lf 1777753)) (lf 16443580601)) (node (node (lf 3825410069) (lf 837768497341087796) (lf 3825410069) (lf 3825410069)) (node (lf 34638576115739) (lf 124807723646988) (lf 34638576115739) (lf 34638576115739)) (node (lf 9371954918371161194702) (lf 1153018271696814102) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3293461)) (node (node (lf 122606218076311) (lf 9371765743541136310324) (lf 122606218076311) (lf 122606218076311)) (node (lf 11953940559313576148996) (lf 1022421579755667488) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960214593576) (lf 1153024870511509552) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3375445))) (node (node (node (lf 122887) (lf 123155906601056) (lf 122887) (lf 122887)) (node (lf 8560118009301034123428) (lf 8265069188806141919290) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107603027) (lf 127558584352872) (lf 6107603027) (lf 6107603027)) (lf 2056439)) (node (node (lf 11879587985) (lf 1144027563506122759) (lf 11879587985) (lf 11879587985)) (node (lf 134702591025317) (lf 1080987063388209236) (lf 134702591025317) (lf 134702591025317)) (node (lf 1558296054712647706) (lf 7969714093854136991758) (lf 1558296054712647706) (lf 1558296054712647706)) (lf 208914994790492)) (node (node (lf 1269787) (lf 1035927980457377846) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 1022424877082640398) (lf 4094124085) (lf 4094124085)) (node (lf 123710025179297) (lf 1153042461221421082) (lf 123710025179297) (lf 123710025179297)) (lf 3277089)) (node (node (lf 6509830161) (lf 1008905279020630068) (lf 6509830161) (lf 6509830161)) (node (lf 8486466154191170060422) (lf 1022438072698765348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 1153042463234687032) (lf 893003) (lf 893003)) (lf 3473761))) (node (node (node (lf 1384583) (lf 819754097288069172) (lf 1384583) (lf 1384583)) (node (lf 16040386703) (lf 9371909862027747311674) (lf 16040386703) (lf 16040386703)) (node (lf 64327135043605) (lf 792718200033984524) (lf 64327135043605) (lf 64327135043605)) (lf 7852564533)) (node (node (lf 7748434236364146507923) (lf 1035945571099918422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 8855473100950141190230) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1153049057485979662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445881521099197104318)) (node (node (lf 120407194820755) (lf 1026933975342153806) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551866527) (lf 1022438071625023508) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892579) (lf 8117396142730743578656) (lf 1892579) (lf 1892579)) (lf 3309873)) (node (node (lf 10773132748219717271556) (lf 9372026952319524274228) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15638012101) (lf 1022418282294476848) (lf 15638012101) (lf 15638012101)) (node (lf 925805) (lf 1153042463503122492) (lf 925805) (lf 925805)) (lf 3441009)))) (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 15503532199) (lf 1008906378532257846) (lf 15503532199) (lf 15503532199)) (node (lf 1695823) (lf 1022424880169648188) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 1153049062452035672) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10403045515) (lf 1035927978779656246) (lf 10403045515) (lf 10403045515)) (node (lf 12282405043) (lf 8043744299713359953998) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 990893079265738764) (lf 119311441649815) (lf 119311441649815)) (lf 16577781943)) (node (node (lf 118209782210711) (lf 1144039658604183652) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511025036863824265240) (lf 124804099325964) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123710025097375) (lf 1153025968144105492) (lf 123710025097375) (lf 123710025097375)) (lf 3244301)) (node (node (lf 120958896832660) (lf 1026943870946803808) (lf 120958896832660) (lf 120958896832660)) (node (lf 1597507) (lf 1022418280818081818) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 1153042461892509732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227973))) (node (node (node (lf 1335443) (lf 113260301951054) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 8412724203990356328502) (lf 7046832169) (lf 7046832169)) (node (lf 1695889) (lf 140754334285892) (lf 1695889) (lf 1695889)) (lf 974947)) (node (node (lf 13892837519) (lf 1035930177802911802) (lf 13892837519) (lf 13892837519)) (node (lf 93091568025198314593337380) (lf 9372026966613175435342) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103971162662587912732344344) (lf 1044956066809085964) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17248755897)) (node (node (lf 5973155865) (lf 981883685417205812) (lf 5973155865) (lf 5973155865)) (node (lf 11584834534455804051482) (lf 15235530764) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9371954918370892693662) (lf 1153025968278323222) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3227927)) (node (node (lf 105014031999119) (lf 8043618184630142189620) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026930679425286276) (lf 1022438072430329888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404841) (lf 1153030368069730352) (lf 132506789404841) (lf 132506789404841)) (lf 3227993))) (node (node (node (lf 1171591) (lf 125354929872996) (lf 1171591) (lf 1171591)) (node (lf 12617908388) (lf 963872580610719802) (lf 12617908388) (lf 12617908388)) (node (lf 5839151171) (lf 140753059471464) (lf 5839151171) (lf 5839151171)) (lf 2056419)) (node (node (lf 1543675923) (lf 123154228576340) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 1144039658134208596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610379350227) (lf 1153012773601722382) (lf 122610379350227) (lf 122610379350227)) (lf 1711431637323710524)) (node (node (lf 1270064574753816586) (lf 102265185271866) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1548475) (lf 124809469083662) (lf 1548475) (lf 1548475)) (node (lf 15101305049) (lf 6789149504627947126816) (lf 15101305049) (lf 15101305049)) (lf 3260709)) (node (node (lf 15100813471) (lf 8043744285419708792884) (lf 15100813471) (lf 15100813471)) (node (lf 4899528773) (lf 1022413883576811558) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 8117423179721670639676) (lf 909355) (lf 909355)) (lf 3424615))) (node (node (node (lf 1384581) (lf 98961684070407) (lf 1384581) (lf 1384581)) (node (lf 130854635831438) (lf 8855419042361449857082) (lf 130854635831438) (lf 130854635831438)) (node (lf 1761367) (lf 828750296124751884) (lf 1761367) (lf 1761367)) (lf 16443547829)) (node (node (lf 10182981044251920580612) (lf 1008926172358901850) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802505339063) (lf 8855446081551400173658) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332555817045) (lf 1153006176934510612) (lf 53332555817045) (lf 53332555817045)) (lf 17248952545)) (node (node (lf 8043618172539877081226) (lf 117658348077140) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325151) (lf 140754333892628) (lf 17114325151) (lf 17114325151)) (node (lf 57731139018789) (lf 999902482107170848) (lf 57731139018789) (lf 57731139018789)) (lf 3522869)) (node (node (lf 99517145063587) (lf 8043618185729653817398) (lf 99517145063587) (lf 99517145063587)) (node (lf 1663051) (lf 1022425978875985968) (lf 1663051) (lf 1663051)) (node (lf 8523751535) (lf 8117450202418946539582) (lf 8523751535) (lf 8523751535)) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 1144014369366638646) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 1044959920737026108) (lf 13893198023) (lf 13893198023)) (lf 17248952559)) (node (node (lf 1206973497100812292) (lf 1144014369970962486) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550856883) (lf 9371909873022863589454) (lf 12550856883) (lf 12550856883)) (node (lf 135804653068439) (lf 972880879511109644) (lf 135804653068439) (lf 135804653068439)) (lf 17249001657)) (node (node (lf 7896026205551489900678) (lf 1080990363466727526) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639145) (lf 124805307432972) (lf 12416639145) (lf 12416639145)) (node (lf 122610245099679) (lf 1153042460818767892) (lf 122610245099679) (lf 122610245099679)) (lf 3162383)) (node (node (lf 88521357582479) (lf 1035953269224816740) (lf 88521357582479) (lf 88521357582479)) (node (lf 13624729795) (lf 1044959918455324698) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 1153025969352065062) (lf 1908841) (lf 1908841)) (lf 3211591))) (node (node (node (lf 106501) (lf 10603888647) (lf 106501) (lf 106501)) (node (lf 12416524455) (lf 8855464076158700388406) (lf 12416524455) (lf 12416524455)) (node (lf 1843401) (lf 140752723689542) (lf 1843401) (lf 1843401)) (lf 811059)) (node (node (lf 2214731791) (lf 1144016568860000314) (lf 2214731791) (lf 2214731791)) (node (lf 101716973740197) (lf 1144031961552699476) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272279) (lf 1153002877996924942) (lf 15101272279) (lf 15101272279)) (lf 1153056760913395896)) (node (node (lf 14563877015) (lf 1144013272002838580) (lf 14563877015) (lf 14563877015)) (node (lf 103916399648923) (lf 1022398488803180558) (lf 103916399648923) (lf 103916399648923)) (node (lf 193520556802136) (lf 1153049058022850582) (lf 193520556802136) (lf 193520556802136)) (lf 3162395)) (node (node (lf 7010483411371519295630) (lf 8855274923874838855732) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 98531217821732469624815622) (lf 140754333990944) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 140752387964976) (lf 132506789388489) (lf 132506789388489)) (lf 3359067))) (node (node (node (lf 204817) (lf 131951999623280) (lf 204817) (lf 204817)) (node (lf 1540260) (lf 1035930175722389562) (lf 1540260) (lf 1540260)) (node (lf 14698569923) (lf 846754799297871884) (lf 14698569923) (lf 14698569923)) (lf 1859763)) (node (node (lf 10403094675) (lf 126452763508820) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 8265123247394833252438) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510733439131) (lf 8117414147233648443406) (lf 121510733439131) (lf 121510733439131)) (lf 210015244697662)) (node (node (lf 12550660251) (lf 1026922980225876026) (lf 12550660251) (lf 12550660251)) (node (lf 8523341883) (lf 1022405086275698708) (lf 8523341883) (lf 8523341883)) (node (lf 17248821465) (lf 6789194540624220913696) (lf 17248821465) (lf 17248821465)) (lf 3211559)) (node (node (lf 1335331) (lf 8855419039062914973748) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 1022424878693253158) (lf 7047028805) (lf 7047028805)) (node (lf 13355938164704931299370) (lf 1153029269363392572) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3228009))) (node (node (node (lf 1646737) (lf 1026919677798285319) (lf 1646737) (lf 1646737)) (node (lf 7583703057) (lf 9371954898024021098554) (lf 7583703057) (lf 7583703057)) (node (lf 12618104419557713788998) (lf 122056528363532) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8523800631)) (node (node (lf 12147957909) (lf 1080983766396960858) (lf 12147957909) (lf 12147957909)) (node (lf 135801968320663) (lf 8855473103149164445786) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305051) (lf 1153011674492731412) (lf 15101305051) (lf 15101305051)) (lf 3416479)) (node (node (lf 12684845205) (lf 126454441230420) (lf 12684845205) (lf 12684845205)) (node (lf 4228358177) (lf 1022413882503069718) (lf 4228358177) (lf 4228358177)) (node (lf 1099005867797004484) (lf 7305793446681575456800) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3359035)) (node (node (lf 12148088997) (lf 8855274924974350483510) (lf 12148088997) (lf 12148088997)) (node (lf 1663171) (lf 140752723509296) (lf 1663171) (lf 1663171)) (node (lf 8523735119) (lf 1153042463637340222) (lf 8523735119) (lf 8523735119)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 98966650126343) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 8486466144289054965814) (lf 2751782949) (lf 2751782949)) (node (lf 13893165199) (lf 1044959920871243838) (lf 13893165199) (lf 13893165199)) (lf 141303419314353)) (node (node (lf 1171471) (lf 102263641767994) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 9371927887421373104206) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 122058944577548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17248985321)) (node (node (lf 2214797335) (lf 1144046255673950320) (lf 2214797335) (lf 2214797335)) (node (lf 833265998702641304) (lf 138000520839180) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 140202699579599) (lf 6789122477532624715798) (lf 140202699579599) (lf 140202699579599)) (lf 3178773)) (node (node (lf 122606352326799) (lf 1144046257351671920) (lf 122606352326799) (lf 122606352326799)) (node (lf 1613893) (lf 1022408385615937568) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 140752387883046) (lf 62129454243913) (lf 62129454243913)) (lf 3359055))) (node (node (node (lf 1220741) (lf 119857371365381) (lf 1220741) (lf 1220741)) (node (lf 15637749925) (lf 9372026953419035902006) (lf 15637749925) (lf 15637749925)) (node (lf 1974417) (lf 140754334449752) (lf 1974417) (lf 1974417)) (lf 2056437)) (node (node (lf 3288604689) (lf 981897977524863054) (lf 3288604689) (lf 3288604689)) (node (lf 99517816152213) (lf 1080983764853276756) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272217) (lf 1153006176531857422) (lf 15101272217) (lf 15101272217)) (lf 2089211)) (node (node (lf 12416458905) (lf 963870386419318838) (lf 12416458905) (lf 12416458905)) (node (lf 1126004372998078618) (lf 1022408384407977998) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401323098144) (lf 8117414153830718210074) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3293467)) (node (node (lf 8191210140627843072142) (lf 8265069185507607035956) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 127008023044291) (lf 1022420480512458788) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175145129) (lf 8117423177522647384120) (lf 16175145129) (lf 16175145129)) (lf 3539291))) (node (node (node (lf 598057) (lf 139648581017726) (lf 598057) (lf 598057)) (node (lf 12819243151) (lf 8265105217603160948794) (lf 12819243151) (lf 12819243151)) (node (lf 51133264076869) (lf 882786895388639244) (lf 51133264076869) (lf 51133264076869)) (lf 958565)) (node (node (lf 12013723795) (lf 981902375437156438) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 8486511197877514797142) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610245001371) (lf 1153030365788028942) (lf 122610245001371) (lf 122610245001371)) (lf 141304358756543)) (node (node (lf 12550627467) (lf 113260301549646) (lf 12550627467) (lf 12550627467)) (node (lf 105015911309471) (lf 1022418280415428628) (lf 105015911309471) (lf 105015911309471)) (node (lf 9445746397716005191840) (lf 999895885037305888) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326247)) (node (node (lf 12013854883) (lf 9371954894725486215220) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 124809469280294) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 8117540273311982485564) (lf 1859787) (lf 1859787)) (lf 3457387))) (node (node (node (lf 7379454317793767374980) (lf 1144013270325116980) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1974449) (lf 8855473085556978401338) (lf 1974449) (lf 1974449)) (node (lf 12618104419007622332438) (lf 122056931065868) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2089207)) (node (node (lf 10256777027746147745798) (lf 1144034161180262490) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076626847213796245654) (lf 9371972933313251541088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195735) (lf 7010609506107596963860) (lf 123710025195735) (lf 123710025195735)) (lf 3178761)) (node (node (lf 14832378005) (lf 1008923974879150166) (lf 14832378005) (lf 14832378005)) (node (lf 4094107697) (lf 1022424877619511318) (lf 4094107697) (lf 4094107697)) (node (lf 57731273252903) (lf 8560280130087163756576) (lf 57731273252903) (lf 57731273252903)) (lf 3506491)) (node (node (lf 8412526037914533249156) (lf 8043708257722201391158) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698537163) (lf 1022424879901212728) (lf 14698537163) (lf 14698537163)) (node (lf 1974511) (lf 1153042464039993412) (lf 1974511) (lf 1974511)) (lf 3391869))))) (node (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 88859811120682653817520134) (lf 9371873831031705026614) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1810635) (lf 140752723574840) (lf 1810635) (lf 1810635)) (node (lf 2089199) (lf 1153049061244076102) (lf 2089199) (lf 2089199))) (node (node (lf 5033271307) (lf 981884783251111990) (lf 5033271307) (lf 5033271307)) (node (lf 3691421747) (lf 1008919572671791182) (lf 3691421747) (lf 3691421747)) (node (lf 135804653084887) (lf 140749299908620) (lf 135804653084887) (lf 135804653084887)) (lf 17114783959)) (node (node (lf 100615985488019) (lf 1035953267547095140) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655833) (lf 9371981942711529554020) (lf 3825655833) (lf 3825655833)) (node (lf 140202833862871) (lf 7231979442191768993812) (lf 140202833862871) (lf 140202833862871)) (lf 3326217)) (node (node (lf 990895282853200020) (lf 1035947771666677850) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1441185969646010400) (lf 140754333909014) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 128108608413863) (lf 1153024869706203172) (lf 128108608413863) (lf 128108608413863)) (lf 3522881))) (node (node (node (lf 1204363) (lf 102265185673274) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 8486484158687564480566) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092016033906830) (lf 124809469526084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 958563)) (node (node (lf 10671480971) (lf 1008908580172857402) (lf 10671480971) (lf 10671480971)) (node (lf 33538930286613) (lf 9371972923417646891086) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348821) (lf 122060286918668) (lf 53332287348821) (lf 53332287348821)) (lf 16443449529)) (node (node (lf 5972893717) (lf 927840489888661556) (lf 5972893717) (lf 5972893717)) (node (lf 34638576050203) (lf 124807857881100) (lf 34638576050203) (lf 34638576050203)) (node (lf 8265145767599913156766) (lf 8117414151631694954518) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326229)) (node (node (lf 105014032031887) (lf 7600896326860307644468) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115941660810297348) (lf 1022424878290599968) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404901) (lf 8117423173124600873008) (lf 132506789404901) (lf 132506789404901)) (lf 3424597))) (node (node (node (lf 188423) (lf 123155906297863) (lf 188423) (lf 188423)) (node (lf 3959775267) (lf 8486430117691059191866) (lf 3959775267) (lf 3959775267)) (node (lf 5704933443) (lf 17181687907) (lf 5704933443) (lf 5704933443)) (lf 2023651)) (node (node (lf 1319057) (lf 1144027564110495822) (lf 1319057) (lf 1319057)) (node (lf 134702591025301) (lf 1144037459110920276) (lf 134702591025301) (lf 134702591025301)) (node (lf 1558296054712582170) (lf 999887087736193038) (lf 1558296054712582170) (lf 1558296054712582170)) (lf 208914994790460)) (node (node (lf 50031738707987) (lf 1080963976731164726) (lf 50031738707987) (lf 50031738707987)) (node (lf 499765) (lf 1022425976594284558) (lf 499765) (lf 499765)) (node (lf 17248821471) (lf 140752387784730) (lf 17248821471) (lf 17248821471)) (lf 3178789)) (node (node (lf 1297089471455625232) (lf 1026919677798547508) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8486466157489772093574) (lf 1044959919126413348) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 1044957171689521208) (lf 892971) (lf 892971)) (lf 3490145))) (node (node (node (lf 1646727) (lf 837768495797583924) (lf 1646727) (lf 1646727)) (node (lf 104465417158798) (lf 8265123232001670463546) (lf 104465417158798) (lf 104465417158798)) (node (lf 102762974726248130400632900) (lf 140747823333388) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852433461)) (node (node (lf 1220629) (lf 1080981567239487574) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 9372026971011221946454) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224362949183415074970) (lf 5903633724897170210836) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 9408965512754617893054)) (node (node (lf 102815008776331) (lf 1035941174596911182) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819292319) (lf 124809469132820) (lf 12819292319) (lf 12819292319)) (node (lf 1859779) (lf 8560118000500578123808) (lf 1859779) (lf 1859779)) (lf 3375413)) (node (node (lf 10773348921001831055364) (lf 7600896327959819272246) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1777865) (lf 1022420481317765168) (lf 1777865) (lf 1777865)) (node (lf 893029) (lf 140752388063292) (lf 893029) (lf 893029)) (lf 3457393)))) (node (node (node (node (lf 286731) (lf 3441023) (lf 286731) (lf 286731)) (node (lf 127005875314855) (lf 1026920777310175286) (lf 127005875314855) (lf 127005875314855)) (node (lf 1504262753983479878) (lf 1022435875286089788) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 13577312605488510992432) (lf 140752388325468) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624270987) (lf 1035927978913873974) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 8265105228598277226574) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631447) (lf 140749836845068) (lf 122609976631447) (lf 122609976631447)) (lf 16577650871)) (node (node (lf 6715326495144419672198) (lf 1144039658134208519) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974313) (lf 124804502028300) (lf 101717107974313) (lf 101717107974313)) (node (lf 140202833862815) (lf 1153029266679037972) (lf 140202833862815) (lf 140202833862815)) (lf 3260685)) (node (node (lf 88521357615247) (lf 1035951070201561184) (lf 88521357615247) (lf 88521357615247)) (node (lf 4765294659) (lf 1022420479841370138) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 1153018272770555942) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260741))) (node (node (node (lf 1597587) (lf 113260301967438) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 8855446061760190873654) (lf 7046897705) (lf 7046897705)) (node (lf 15101190345) (lf 1022435875957178438) (lf 15101190345) (lf 15101190345)) (lf 974931)) (node (node (lf 7600770206283894702214) (lf 1035930177937129530) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93091568025198314593337364) (lf 981902372551442516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691760790363645214744) (lf 140752253059084) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 15638143161)) (node (node (lf 10268893333) (lf 1008905283181477940) (lf 10268893333) (lf 10268893333)) (node (lf 11584834534455803985946) (lf 127558583386124) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9371950412022486253726) (lf 1153030366324899862) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3277079)) (node (node (lf 122606218043535) (lf 8264979113515059462196) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 124809469231136) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 1153040263674527792) (lf 15638257865) (lf 15638257865)) (lf 3277145))) (node (node (node (lf 1237127) (lf 126454441484390) (lf 1237127) (lf 1237127)) (node (lf 12617908388) (lf 981886979388637242) (lf 12617908388) (lf 12617908388)) (node (lf 14698602707) (lf 720654007852449804) (lf 14698602707) (lf 14698602707)) (lf 2056403)) (node (node (lf 1812111379) (lf 123154362794068) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 1080990361923141716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610379350219) (lf 1153018271159943182) (lf 122610379350219) (lf 122610379350219)) (lf 2089087)) (node (node (lf 10404369013426299748362) (lf 963872585442574394) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1548469) (lf 1044959917650018318) (lf 1548469) (lf 1548469)) (node (lf 123709890961569) (lf 7231871362397781671968) (lf 123709890961569) (lf 123709890961569)) (lf 3309861)) (node (node (lf 15100813465) (lf 9371909858729212428340) (lf 15100813465) (lf 15100813465)) (node (lf 5973286983) (lf 1022418281623388198) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 1153025970828460092) (lf 811083) (lf 811083)) (lf 3457383))) (node (node (node (lf 1646725) (lf 981883683739484212) (lf 1646725) (lf 1646725)) (node (lf 130854635749518) (lf 9371927876426256826426) (lf 130854635749518) (lf 130854635749518)) (node (lf 48934106587159) (lf 882793492458504204) (lf 48934106587159) (lf 48934106587159)) (lf 2023543)) (node (node (lf 10182981059645284720644) (lf 1026940570734198874) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101717107859607) (lf 9371954915616207143002) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321755) (lf 6493974571253223391252) (lf 6510321755) (lf 6510321755)) (lf 141304291786976)) (node (node (lf 10805797013) (lf 119857371365460) (lf 10805797013) (lf 10805797013)) (node (lf 1144019321196298398) (lf 1022405086409916438) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 107598678076773038304280644) (lf 1153024869437767712) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408183)) (node (node (lf 12148056227) (lf 8264979114614571089974) (lf 12148056227) (lf 12148056227)) (node (lf 6107553867) (lf 1022435874480783408) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 1153030369009254462) (lf 7584211023) (lf 7584211023)) (lf 3424627)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573189) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 8043744286519220420662) (lf 15503646887) (lf 15503646887)) (node (lf 14966972619) (lf 140752723607612) (lf 14966972619) (lf 14966972619)) (lf 141303419363505)) (node (node (lf 1206973497100812292) (lf 927843786745823290) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12282388643) (lf 8265123242996786741326) (lf 12282388643) (lf 12282388643)) (node (lf 135804116066455) (lf 990895278289027084) (lf 135804116066455) (lf 135804116066455)) (lf 16577798361)) (node (node (lf 7896026205551422750854) (lf 1144040758115811430) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639129) (lf 124805575901196) (lf 12416639129) (lf 12416639129)) (node (lf 140202699612367) (lf 140752387735572) (lf 140202699612367) (lf 140202699612367)) (lf 3211535)) (node (node (lf 105014166282391) (lf 1144039660281905252) (lf 105014166282391) (lf 105014166282391)) (node (lf 14161600707) (lf 140752723329050) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 1153030367398641702) (lf 62129454243941) (lf 62129454243941)) (lf 3260743))) (node (node (node (lf 172037) (lf 10604306516) (lf 172037) (lf 172037)) (node (lf 15637749927) (lf 9371972910223507357750) (lf 15637749927) (lf 15637749927)) (node (lf 1974473) (lf 124809469689944) (lf 1974473) (lf 1974473)) (lf 679987)) (node (node (lf 3288473615) (lf 1144016568994218042) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740181) (lf 1008926169741606996) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384969) (lf 5903633721598635327502) (lf 14564384969) (lf 14564384969)) (lf 1108019664322756792)) (node (node (lf 10805780629) (lf 837769596852715574) (lf 10805780629) (lf 10805780629)) (node (lf 1126004373065261234) (lf 1022399588314824718) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1585320401323098144) (lf 6493974574551758274586) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3195163)) (node (node (lf 8191075032088930599054) (lf 9371783757939645825076) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 127007083520195) (lf 1022408385884373028) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638241481) (lf 1153049059767681072) (lf 15638241481) (lf 15638241481)) (lf 3391835))) (node (node (node (lf 335889) (lf 131951999451143) (lf 335889) (lf 335889)) (node (lf 12819243175) (lf 1080966172667183162) (lf 12819243175) (lf 12819243175)) (node (lf 14698569875) (lf 990869989521211404) (lf 14698569875) (lf 14698569875)) (lf 1728691)) (node (node (lf 12013707411) (lf 131950321729620) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 8486484176279750525014) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733373595) (lf 1153024868229808142) (lf 121510733373595) (lf 121510733373595)) (lf 210015244632126)) (node (node (lf 14698143899) (lf 1035930179480633402) (lf 14698143899) (lf 14698143899)) (node (lf 8523341879) (lf 1022407285298987028) (lf 8523341879) (lf 8523341879)) (node (lf 15101272225) (lf 7231916398394055458848) (lf 15101272225) (lf 15101272225)) (lf 3227943)) (node (node (lf 2617548835) (lf 9371927873127721943092) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 1022425978204897318) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 8117459208518689669180) (lf 1958115) (lf 1958115)) (lf 3309929))) (node (node (node (lf 1384601) (lf 1026919680147488820) (lf 1384601) (lf 1384601)) (node (lf 1369155862660448272) (lf 8486529196882861523002) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 12617969311018801217558) (lf 140748226035724) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 7986798679)) (node (node (lf 810731505810817156) (lf 1144034160575987717) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 9371981937213971415130) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 6789194534027151147028) (lf 15101305051) (lf 15101305051)) (lf 3514795)) (node (node (lf 14832328853) (lf 131951999451220) (lf 14832328853) (lf 14832328853)) (node (lf 4228325425) (lf 1022418280549646358) (lf 4228325425) (lf 4228325425)) (node (lf 1099005867797004452) (lf 8560172043696106668064) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3391803)) (node (node (lf 15369314469) (lf 9371783759039157452854) (lf 15369314469) (lf 15369314469)) (node (lf 1794251) (lf 140754334122032) (lf 1794251) (lf 1794251)) (node (lf 16175194343) (lf 1153049060707205182) (lf 16175194343) (lf 16175194343)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 100066161770501) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 8855401025763917086774) (lf 3288670247) (lf 3288670247)) (node (lf 14966972559) (lf 140754334236734) (lf 14966972559) (lf 14966972559)) (lf 16175145137)) (node (node (lf 1215980696489771014) (lf 963872583899070522) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 6863008549520194945170) (lf 8486511193479468286030) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076770979996205891734) (lf 140750642249740) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248985305)) (node (node (lf 3825410071) (lf 1144046255204073479) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 124806918242316) (lf 1531963) (lf 1531963)) (node (lf 122609976598687) (lf 7231844335302459260950) (lf 122609976598687) (lf 122609976598687)) (lf 3195157)) (node (node (lf 122608365609119) (lf 8264961099116549947444) (lf 122608365609119) (lf 122608365609119)) (node (lf 55531042021443) (lf 1022413883174158368) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129454243881) (lf 8117396151526836600880) (lf 62129454243881) (lf 62129454243881)) (lf 3408207))) (node (node (node (lf 1351813) (lf 119857371717722) (lf 1351813) (lf 1351813)) (node (lf 12416589993) (lf 927843783457488954) (lf 12416589993) (lf 12416589993)) (node (lf 1080987069697294480) (lf 1044959922884509788) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 2007267)) (node (node (lf 10805715087) (lf 1008919575289135182) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447589) (lf 1144034160575987796) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008925627905540248) (lf 6125039686479826386958) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2056411)) (node (node (lf 14563942553) (lf 981884784928833590) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 1022413881966198798) (lf 1548349) (lf 1548349)) (node (lf 15101321437) (lf 1153024869035114522) (lf 15101321437) (lf 15101321437)) (lf 3178785)) (node (node (lf 8191210140077751713934) (lf 9371873829932193398836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023109831) (lf 1022424878559035428) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855486620552901755048) (lf 1153025970560024632) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3318163))) (node (node (node (lf 79791760605869320014184452) (lf 139648580960263) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16040583345) (lf 8412679170193105797178) (lf 16040583345) (lf 16040583345)) (node (lf 51133264076821) (lf 140747420631052) (lf 51133264076821) (lf 51133264076821)) (lf 958549)) (node (node (lf 14161207443) (lf 981902375571374166) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 8855446079352376918102) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 1153040261392826382) (lf 120410684874907) (lf 120410684874907)) (lf 9445881521099734106334)) (node (node (lf 14698111115) (lf 963883580558852174) (lf 14698111115) (lf 14698111115)) (node (lf 140200551866551) (lf 1022420479438716948) (lf 140200551866551) (lf 140200551866551)) (node (lf 827491) (lf 1153018272367902752) (lf 827491) (lf 827491)) (lf 3211569)) (node (node (lf 1017911383462019235) (lf 9371972909123995729972) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15638012103) (lf 1044959919260631078) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 999917877149237308) (lf 2056395) (lf 2056395)) (lf 3285391))) (node (node (node (lf 1138699) (lf 1144013269854748679) (lf 1138699) (lf 1138699)) (node (lf 16174686353) (lf 9371981919621785370682) (lf 16174686353) (lf 16174686353)) (node (lf 122610110882003) (lf 140748628738060) (lf 122610110882003) (lf 122610110882003)) (lf 2023655)) (node (node (lf 84023517546404981246148614) (lf 1026943869403299936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 8855473106447699329120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195727) (lf 7231970434992514236436) (lf 123710025195727) (lf 123710025195727)) (lf 3211529)) (node (node (lf 14832607393) (lf 1035945572643422294) (lf 14832607393) (lf 14832607393)) (node (lf 4094107681) (lf 1022425977131155478) (lf 4094107681) (lf 4094107681)) (node (lf 61029808136231) (lf 1153042461624074272) (lf 61029808136231) (lf 61029808136231)) (lf 3522875)) (node (node (lf 1368103) (lf 8265069186607118663734) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 1022425979412856888) (lf 13893197963) (lf 13893197963)) (node (lf 17114718439) (lf 1153049061109858372) (lf 17114718439) (lf 17114718439)) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 10847144912192706764806) (lf 963870381587464246) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1810629) (lf 140754334187576) (lf 1810629) (lf 1810629)) (node (lf 1958095) (lf 1153042465382170712) (lf 1958095) (lf 1958095))) (node (node (lf 1812062219) (lf 981884783385329718) (lf 1812062219) (lf 1812062219)) (node (lf 3959857203) (lf 1080977167783460942) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 882806686598234124) (lf 122610110881943) (lf 122610110881943)) (lf 17114783927)) (node (node (lf 118208171532435) (lf 1035953267681312868) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639465) (lf 9372026978707803340900) (lf 3825639465) (lf 3825639465)) (node (lf 123710025162911) (lf 7969849205141493235732) (lf 123710025162911) (lf 123710025162911)) (lf 3178765)) (node (node (lf 120958896832666) (lf 1080983767940464730) (lf 120958896832666) (lf 120958896832666)) (node (lf 1441185969645944864) (lf 1022405086678351898) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 131407143297191) (lf 1153025969217847332) (lf 131407143297191) (lf 131407143297191)) (lf 3547567))) (node (node (node (lf 1335435) (lf 102265185058823) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 8855419040162426601526) (lf 7046766629) (lf 7046766629)) (node (lf 1843407) (lf 1044959921273897028) (lf 1843407) (lf 1843407)) (lf 958547)) (node (node (lf 113810124955787) (lf 1026922978548154426) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339638464533) (lf 8855473096552094679118) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348761) (lf 140751984590860) (lf 53332287348761) (lf 53332287348761)) (lf 17248887001)) (node (node (lf 3825475609) (lf 98966650388532) (lf 3825475609) (lf 3825475609)) (node (lf 32439015923739) (lf 124809065988108) (lf 32439015923739) (lf 32439015923739)) (node (lf 9371954918371161194654) (lf 999902481436082198) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3162391)) (node (node (lf 122606218076303) (lf 837768492375031860) (lf 122606218076303) (lf 122606218076303)) (node (lf 15369543875) (lf 1022425977802244128) (lf 15369543875) (lf 15369543875)) (node (lf 15638257893) (lf 1153025970023153712) (lf 15638257893) (lf 15638257893)) (lf 3424599))) (node (node (node (lf 319495) (lf 123155906617440) (lf 319495) (lf 319495)) (node (lf 3959775243) (lf 8855364999165921312826) (lf 3959775243) (lf 3959775243)) (node (lf 5704933395) (lf 17181728990) (lf 5704933395) (lf 5704933395)) (lf 2023635)) (node (node (lf 1450129) (lf 117656804573268) (lf 1450129) (lf 1450129)) (node (lf 103915996881045) (lf 1035953265466703956) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765561280206010400794) (lf 1153009475066789902) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 208914994659388)) (node (node (lf 50031738707979) (lf 1144014371514466358) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107381) (lf 1022435872199081998) (lf 12685107381) (lf 12685107381)) (node (lf 15101321377) (lf 1153049058291286042) (lf 15101321377) (lf 15101321377)) (lf 3195173)) (node (node (lf 10805829785) (lf 1080962874132299828) (lf 10805829785) (lf 10805829785)) (node (lf 8486466157489704943750) (lf 140752723410980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909411) (lf 140752388030520) (lf 909411) (lf 909411)) (lf 3424613))) (node (node (node (lf 1187973) (lf 927840488210939956) (lf 1187973) (lf 1187973)) (node (lf 130854635831462) (lf 8412697184591615311930) (lf 130854635831462) (lf 130854635831462)) (node (lf 102762974726248130400632852) (lf 747685501624123404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007269)) (node (node (lf 46732801155093) (lf 1144031962157006934) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 8412724223781565628506) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956382669815962) (lf 6789077440436839301140) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249067249)) (node (node (lf 120407194820747) (lf 1080977170870698062) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325175) (lf 1044959918052671508) (lf 17114325175) (lf 17114325175)) (node (lf 1859747) (lf 1153022670414479392) (lf 1859747) (lf 1859747)) (lf 3424565)) (node (node (lf 88255274414891845003001860) (lf 837769591886659638) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1908937) (lf 1022421580829409328) (lf 1908937) (lf 1908937)) (node (lf 1957999) (lf 1153049060572987452) (lf 1957999) (lf 1957999)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3473791) (lf 548875) (lf 548875)) (node (lf 12282290339) (lf 1035927976699134006) (lf 12282290339) (lf 12282290339)) (node (lf 1504262753983479822) (lf 1130524465366270012) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1657386792662171696) (lf 1153049062720471132) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 13624369291) (lf 1080963975053443126) (lf 13624369291) (lf 13624369291)) (node (lf 12148170915) (lf 8486466157483194499150) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 855787287454646284) (lf 118211661586583) (lf 118211661586583)) (lf 17249001705)) (node (node (lf 7895918115861830975622) (lf 1144039658738401380) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974297) (lf 124804636262412) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245099727) (lf 1153030366190682132) (lf 122610245099727) (lf 122610245099727)) (lf 3293453)) (node (node (lf 105014166282395) (lf 1080987066475348064) (lf 105014166282395) (lf 105014166282395)) (node (lf 13356277955) (lf 1022424877887946778) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 8117414160427787976742) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342661))) (node (node (node (lf 1597603) (lf 10603888645) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 9371954895824997842998) (lf 11342766245) (lf 11342766245)) (node (lf 16175079631) (lf 124809469542470) (lf 16175079631) (lf 16175079631)) (lf 974899)) (node (node (lf 1187857) (lf 1080966174076698682) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 1008923970718318676) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691792317210438467608) (lf 17181687820) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1153056760913527000)) (node (node (lf 10805780631) (lf 1035926880945750068) (lf 10805780631) (lf 10805780631)) (node (lf 11584825526706189451290) (lf 17181728780) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1843297) (lf 1153042460952985622) (lf 1843297) (lf 1843297)) (lf 3293463)) (node (node (lf 122608365592727) (lf 8412553066105004310580) (lf 122608365592727) (lf 122608365592727)) (node (lf 56630687948871) (lf 1044959918857977888) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257833) (lf 999920075367219248) (lf 15638257833) (lf 15638257833)) (lf 3293529))) (node (node (node (lf 1368199) (lf 126454441500774) (lf 1368199) (lf 1368199)) (node (lf 1441956) (lf 1008908577555513402) (lf 1441956) (lf 1441956)) (node (lf 14430134467) (lf 792711602964119564) (lf 14430134467) (lf 14430134467)) (lf 2056371)) (node (node (lf 1812127763) (lf 125353251864660) (lf 1812127763) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 1144040757645852756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610379350171) (lf 1153022669206519822) (lf 122610379350171) (lf 122610379350171)) (lf 210015244697710)) (node (node (lf 10671579283) (lf 981886983952089146) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 140752723230734) (lf 1564735) (lf 1564735)) (node (lf 17248821469) (lf 7969741125347505913888) (lf 17248821469) (lf 17248821469)) (lf 3326245)) (node (node (lf 15100813457) (lf 8265123228703135580212) (lf 15100813457) (lf 15100813457)) (node (lf 7047028807) (lf 1022420480646676518) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 7969876248729490063420) (lf 811051) (lf 811051)) (lf 3178857))) (node (node (node (lf 1253521) (lf 981883683873701940) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 8486511182484352008250) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 972865486348091404) (lf 48934106488855) (lf 48934106488855)) (lf 8523800679)) (node (node (lf 10268876947) (lf 1026940570868416602) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669463) (lf 8855464095949909688410) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869909) (lf 6789122476433113088020) (lf 6241869909) (lf 6241869909)) (lf 3260675)) (node (node (lf 12684894363) (lf 123155906297940) (lf 12684894363) (lf 12684894363)) (node (lf 4228358201) (lf 1022407285433204758) (lf 4228358201) (lf 4228358201)) (node (lf 107598678076773038304280612) (lf 8117423164328507850784) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424567)) (node (node (lf 15369281699) (lf 8412553067204515938358) (lf 15369281699) (lf 15369281699)) (node (lf 6107521035) (lf 1022438073504071728) (lf 6107521035) (lf 6107521035)) (node (lf 8523735143) (lf 8117540274411494113342) (lf 8523735143) (lf 8523735143)) (lf 3539315)))) (node (node (node (node (lf 1138821) (lf 139647037456389) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 8265105215404137693238) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893197967) (lf 140754334220348) (lf 13893197967) (lf 13893197967)) (lf 16175194289)) (node (node (lf 147335430619140) (lf 927843786880041018) (lf 147335430619140) (lf 147335430619140)) (node (lf 12282388627) (lf 8486484171881704013902) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 140750105313292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577798329)) (node (node (lf 1253401) (lf 1144040758250029158) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 124805710135308) (lf 12416622761) (lf 12416622761)) (node (lf 122610245034143) (lf 1153049057888632852) (lf 122610245034143) (lf 122610245034143)) (lf 3244303)) (node (node (lf 122606352326807) (lf 1080990365010231398) (lf 122606352326807) (lf 122606352326807)) (node (lf 14161633475) (lf 140754333941786) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 1153040263003439142) (lf 57731273498697) (lf 57731273498697)) (lf 3293511))) (node (node (node (lf 303109) (lf 117658348462166) (lf 303109) (lf 303109)) (node (lf 11879653541) (lf 8855473083357955145782) (lf 11879653541) (lf 11879653541)) (node (lf 1974497) (lf 1044959922616074328) (lf 1974497) (lf 1974497)) (lf 13651122103079349665842)) (node (node (lf 2214731789) (lf 113258758045774) (lf 2214731789) (lf 2214731789)) (node (lf 103915996995749) (lf 1026940568519524436) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384921) (lf 6124994650483552600078) (lf 14564384921) (lf 14564384921)) (lf 1153056760108089528)) (node (node (lf 12416393365) (lf 927841589400289334) (lf 12416393365) (lf 12416393365)) (node (lf 1126004373065261210) (lf 1022405085873045518) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 193520556802080) (lf 1153009475872096282) (lf 193520556802080) (lf 193520556802080)) (lf 3244315)) (node (node (lf 8191210140627843104918) (lf 927840484922605620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 118211393167559) (lf 1022413883442593828) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241449) (lf 8117414170323392626744) (lf 15638241449) (lf 15638241449)) (lf 3440987))) (node (node (node (lf 598033) (lf 131951999639664) (lf 598033) (lf 598033)) (node (lf 11879637135) (lf 1144016568389894202) (lf 11879637135) (lf 11879637135)) (node (lf 981902380672499858) (lf 122055320256524) (lf 981902380672499858) (lf 981902380672499858)) (lf 9224480056518695862450)) (node (node (lf 14161191059) (lf 139646903238740) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 8855419057754612645974) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245066955) (lf 1153025967741452302) (lf 122610245066955) (lf 122610245066955)) (lf 141304358887647)) (node (node (lf 12550627475) (lf 1080966175754420282) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 1022408384810631188) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345441441) (lf 7305703374689027883040) (lf 141302345441441) (lf 141302345441441)) (lf 3260711)) (node (node (lf 11208532131) (lf 8486511179185817124916) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 1022435873809694758) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 999907981544439868) (lf 2056431) (lf 2056431)) (lf 3342697))) (node (node (node (lf 1646745) (lf 1035926879268028468) (lf 1646745) (lf 1646745)) (node (lf 1450153) (lf 8855464078357723643962) (lf 1450153) (lf 1450153)) (node (lf 12618104419557713788950) (lf 846767993437601804) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 7986798647)) (node (node (lf 1237015) (lf 1144034161046044762) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 9372026973210245202010) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810651) (lf 1153018271562596372) (lf 1810651) (lf 1810651)) (lf 3547567)) (node (node (lf 14832607387) (lf 139648580960340) (lf 14832607387) (lf 14832607387)) (node (lf 4228325409) (lf 1022420479572934678) (lf 4228325409) (lf 4228325409)) (node (lf 1099004218327990436) (lf 8560181050895361425440) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3440955)) (node (node (lf 125906229469349) (lf 927841584434233398) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663115) (lf 1022420481854636088) (lf 1663115) (lf 1663115)) (node (lf 17114734831) (lf 1153030369411907652) (lf 17114734831) (lf 17114734831)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 100066162417718) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 9371909859828724056118) (lf 3825541159) (lf 3825541159)) (node (lf 16040714383) (lf 1022425980218163268) (lf 16040714383) (lf 16040714383)) (lf 17248952497)) (node (node (lf 9961593089371192508422) (lf 981886982274367546) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482805) (lf 8855446074954330406990) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 990900775847247884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17248985273)) (node (node (lf 5972893719) (lf 1144046255808168048) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 124807186710540) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699579551) (lf 7969714098252183502870) (lf 140202699579551) (lf 140202699579551)) (lf 3227925)) (node (node (lf 87421577519247) (lf 8412535051706494795828) (lf 87421577519247) (lf 87421577519247)) (node (lf 55531042054213) (lf 1022418281220735008) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227529) (lf 1153022671488221232) (lf 62129454227529) (lf 62129454227529)) (lf 3440975))) (node (node (node (lf 1613957) (lf 119857371734106) (lf 1613957) (lf 1613957)) (node (lf 15637815465) (lf 7896134307331279798330) (lf 15637815465) (lf 15637815465)) (node (lf 1728595) (lf 140752253116508) (lf 1728595) (lf 1728595)) (lf 2007251)) (node (node (lf 11879456911) (lf 1080977169192976462) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447573) (lf 1026943867054456916) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 6493974567954688507918) (lf 1794139) (lf 1794139)) (lf 2056379)) (node (node (lf 14564139161) (lf 1008906382693105718) (lf 14564139161) (lf 14564139161)) (node (lf 4094124085) (lf 1022418280012775438) (lf 4094124085) (lf 4094124085)) (node (lf 15101321433) (lf 1153025968546758682) (lf 15101321433) (lf 15101321433)) (lf 3211553)) (node (node (lf 1318945) (lf 963869282075836468) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 1022425978070679588) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909421) (lf 1153030368606601272) (lf 909421) (lf 909421)) (lf 3375457))) (node (node (node (lf 1187975) (lf 139648581034110) (lf 1187975) (lf 1187975)) (node (lf 16040468623) (lf 8486466146488078221370) (lf 16040468623) (lf 16040468623)) (node (lf 48933972254741) (lf 720658405899026444) (lf 48933972254741) (lf 48933972254741)) (lf 958517)) (node (node (lf 12013756563) (lf 1008923973335646294) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 9371954913417183887446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 1153042460416114702) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445881521099734106302)) (node (node (lf 14698373275) (lf 981897979068366926) (lf 14698373275) (lf 14698373275)) (node (lf 12819325087) (lf 1022424877485293588) (lf 12819325087) (lf 12819325087)) (node (lf 843875) (lf 7231952427191074488352) (lf 843875) (lf 843875)) (lf 3244337)) (node (node (lf 1351717) (lf 8855473082258443518004) (lf 1351717) (lf 1351717)) (node (lf 1646789) (lf 140752723427366) (lf 1646789) (lf 1646789)) (node (lf 137454927233226) (lf 1153040264479834172) (lf 137454927233226) (lf 137454927233226)) (lf 3375473))) (node (node (node (lf 1006739467) (lf 1144013270459334708) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 9372026955618059157562) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748167) (lf 882802288551657484) (lf 119311441748167) (lf 119311441748167)) (lf 2023639)) (node (node (lf 100615985504407) (lf 1035951068658057312) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 9371981940512506298464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202833862875) (lf 7969840197942238478356) (lf 140202833862875) (lf 140202833862875)) (lf 3227913)) (node (node (lf 14832607381) (lf 1080981568917209174) (lf 14832607381) (lf 14832607381)) (node (lf 4094042145) (lf 124809469149206) (lf 4094042145) (lf 4094042145)) (node (lf 108203214782563847118798918) (lf 140752387833888) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3350935)) (node (node (lf 56628540153895) (lf 8412643139197063512118) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698504387) (lf 1022438074040942648) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 1153040265150922822) (lf 16040911055) (lf 16040911055)) (lf 3441021))))) (node (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 12282306727) (lf 981884780365381686) (lf 12282306727) (lf 12282306727)) (node (lf 14765605060) (lf 1022421581634715708) (lf 14765605060) (lf 14765605060)) (node (lf 1974385) (lf 140752388292696) (lf 1974385) (lf 1974385))) (node (node (lf 5033385995) (lf 1026920779524898870) (lf 5033385995) (lf 5033385995)) (node (lf 3959873587) (lf 1144027563506171982) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 972878680487821324) (lf 135804250415303) (lf 135804250415303)) (lf 16577781975)) (node (node (lf 118209782145171) (lf 1080989263820882020) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639449) (lf 9372026979807314968678) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862863) (lf 8117423157731438084116) (lf 140202833862863) (lf 140202833862863)) (lf 3195149)) (node (node (lf 120958896783508) (lf 1144034162723766362) (lf 120958896783508) (lf 120958896783508)) (node (lf 1441184869865881632) (lf 1022413882771505178) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 135805189808295) (lf 1153030367264423972) (lf 135805189808295) (lf 135805189808295)) (lf 3195205))) (node (node (node (lf 1597579) (lf 102265185689658) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 9371927874227233570870) (lf 3825606697) (lf 3825606697)) (node (lf 1974479) (lf 140752723673156) (lf 1974479) (lf 1974479)) (lf 958515)) (node (node (lf 13892706443) (lf 1026922978682372154) (lf 13892706443) (lf 13892706443)) (node (lf 33538661720085) (lf 9371981930616901648462) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287332377) (lf 122060555386892) (lf 53332287332377) (lf 53332287332377)) (lf 17248886969)) (node (node (lf 5972959257) (lf 963869286907691060) (lf 5972959257) (lf 5972959257)) (node (lf 11584834534455804051498) (lf 124809334456332) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9371954918371161129118) (lf 1153024868766679062) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211543)) (node (node (lf 122608365592731) (lf 7896044232040197341236) (lf 122608365592731) (lf 122608365592731)) (node (lf 15369576645) (lf 1022435873407041568) (lf 15369576645) (lf 15369576645)) (node (lf 16175145191) (lf 1153029268558086192) (lf 16175145191) (lf 16175145191)) (lf 3211609))) (node (node (node (lf 581639) (lf 125354929856612) (lf 581639) (lf 581639)) (node (lf 12685025445) (lf 9371873833230728282170) (lf 12685025445) (lf 12685025445)) (node (lf 6107619411) (lf 17181925598) (lf 6107619411) (lf 6107619411)) (lf 2023603)) (node (node (lf 1204243) (lf 119855827861588) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 1080989262411497556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558295504352788506) (lf 1153011674090078222) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 208914457788476)) (node (node (lf 1270046982567772170) (lf 927843788423544890) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12685107381) (lf 1022438071222370318) (lf 12685107381) (lf 12685107381)) (node (lf 141302345490593) (lf 6493992592248802672672) (lf 141302345490593) (lf 141302345490593)) (lf 3227941)) (node (node (lf 10805829777) (lf 1144013269855010868) (lf 10805829777) (lf 10805829777)) (node (lf 1646665) (lf 140754334023716) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 7969849227131725791292) (lf 909387) (lf 909387)) (lf 3457381))) (node (node (node (lf 1253509) (lf 98964972666932) (lf 1253509) (lf 1253509)) (node (lf 130853696225422) (lf 8486484160886587736122) (lf 130853696225422) (lf 130853696225422)) (node (lf 102762974726246480931749908) (lf 792721498568917004) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2007221)) (node (node (lf 10182836929063844724740) (lf 1008926172224684122) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015777091735) (lf 8486511200076538052698) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810525) (lf 1153003977911222292) (lf 1810525) (lf 1810525)) (lf 17249067233)) (node (node (lf 120409073901723) (lf 1144027565653999694) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551833759) (lf 140752723279892) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 8117414157129253093408) (lf 1876069) (lf 1876069)) (lf 3473717)) (node (node (lf 10773348927599102173188) (lf 7896044233139708969014) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 15638143177) (lf 1022424879364341808) (lf 15638143177) (lf 15638143177)) (node (lf 7584211047) (lf 7969876249829001691198) (lf 7584211047) (lf 7584211047)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 1080963973643927606) (lf 15503515811) (lf 15503515811)) (node (lf 12322920480632667160590) (lf 124809469460540) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1657386792527921200) (lf 140753059430504) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 111061010333835) (lf 1144014369836744758) (lf 111061010333835) (lf 111061010333835)) (node (lf 12148170899) (lf 8855401038958056620110) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 882808885621522444) (lf 122609976533143) (lf 122609976533143)) (lf 17249001689)) (node (node (lf 7896026202252887867526) (lf 1080990363332509798) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 124804904730636) (lf 12416639157) (lf 12416639157)) (node (lf 140202699612375) (lf 1153040261795479572) (lf 140202699612375) (lf 140202699612375)) (lf 3326221)) (node (node (lf 122606352326811) (lf 1144037461258649696) (lf 122606352326811) (lf 122606352326811)) (node (lf 14161584323) (lf 124809469181978) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 1153024869840420902) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 10604290132) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 8486529194683838267446) (lf 11879653543) (lf 11879653543)) (node (lf 15101190289) (lf 1044959921408114758) (lf 15101190289) (lf 15101190289)) (lf 811091)) (node (node (lf 1140973581) (lf 1080966174210916410) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447603) (lf 1080981565829988436) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691792317210304249880) (lf 140753058463756) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 1153056760913526968)) (node (node (lf 12416393367) (lf 1080962877219536948) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559963) (lf 17181925388) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555800609) (lf 140752387751958) (lf 53332555800609) (lf 53332555800609)) (lf 3326231)) (node (node (lf 122608365592719) (lf 8486340042399976734772) (lf 122608365592719) (lf 122608365592719)) (node (lf 98530627489893313900199942) (lf 140752723378208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145189) (lf 1153042462697816112) (lf 16175145189) (lf 16175145189)) (lf 3342681))) (node (node (node (lf 1630343) (lf 131951999451141) (lf 1630343) (lf 1630343)) (node (lf 1540272) (lf 1026922976333430842) (lf 1540272) (lf 1540272)) (node (lf 14430134419) (lf 828740400519954444) (lf 14430134419) (lf 14430134419)) (lf 1859795)) (node (node (lf 10134659219) (lf 125351037140999) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1144046255204073556) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 7010609502809062080526) (lf 121510733439179) (lf 121510733439179)) (lf 1720444884563640382)) (node (node (lf 10671579275) (lf 1008908581716361274) (lf 10671579275) (lf 10671579275)) (node (lf 4228341815) (lf 140754333843470) (lf 4228341815) (lf 4228341815)) (node (lf 15101304993) (lf 8560036935707285307424) (lf 15101304993) (lf 15101304993)) (lf 3162407)) (node (node (lf 1008894837821472912) (lf 8486484157588052852788) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5973286981) (lf 1022421580158320678) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 8117450201319434911804) (lf 614443) (lf 614443)) (lf 3211625))) (node (node (node (lf 1384593) (lf 1026919680013271092) (lf 1384593) (lf 1384593)) (node (lf 7583703081) (lf 8855446063959214129210) (lf 7583703081) (lf 7583703081)) (node (lf 47834326425623) (lf 990879885126008844) (lf 47834326425623) (lf 47834326425623)) (lf 8523800663)) (node (node (lf 12147925139) (lf 1080983766262743130) (lf 12147925139) (lf 12147925139)) (node (lf 100617327796375) (lf 9371972930014716657754) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 1153009475469443092) (lf 6510321749) (lf 6510321749)) (lf 3293443)) (node (node (lf 14832378011) (lf 125354929586260) (lf 14832378011) (lf 14832378011)) (node (lf 4228358193) (lf 1022408384944848918) (lf 4228358193) (lf 4228358193)) (node (lf 128108474179749) (lf 1153025968949411872) (lf 128108474179749) (lf 128108474179749)) (lf 3178809)) (node (node (lf 125906229436579) (lf 8486340043499488362550) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695947) (lf 1044959919931719728) (lf 1695947) (lf 1695947)) (node (lf 7449927759) (lf 999920076306743358) (lf 7449927759) (lf 7449927759)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 98966650126341) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 8412679167994082541622) (lf 1384489) (lf 1384489)) (node (lf 14966972615) (lf 1022424880303865918) (lf 14966972615) (lf 14966972615)) (lf 17248952553)) (node (node (lf 147335631970308) (lf 102263507550266) (lf 147335631970308) (lf 147335631970308)) (node (lf 12550824099) (lf 8855419053356566134862) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 140750239547404) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577667257)) (node (node (lf 1677910037) (lf 1144046255204073477) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 124806381305868) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612319) (lf 1153006177068728342) (lf 140202699612319) (lf 140202699612319)) (lf 3260687)) (node (node (lf 105014166282383) (lf 1144040759793533030) (lf 105014166282383) (lf 105014166282383)) (node (lf 8338874188302428700867) (lf 1022407286104293408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498665) (lf 1153042462026727462) (lf 57731273498665) (lf 57731273498665)) (lf 3342663))) (node (node (node (lf 565253) (lf 117658348478550) (lf 565253) (lf 565253)) (node (lf 12416524453) (lf 9371981917422762115126) (lf 12416524453) (lf 12416524453)) (node (lf 1843345) (lf 140752723837016) (lf 1843345) (lf 1843345)) (lf 2023669)) (node (node (lf 3288473613) (lf 963883579015348302) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995733) (lf 1035947767908483156) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272265) (lf 1153003977508569102) (lf 15101272265) (lf 15101272265)) (lf 1153055660596461752)) (node (node (lf 14563877013) (lf 100066162016310) (lf 14563877013) (lf 14563877013)) (node (lf 1126003273486450842) (lf 1022407284896333838) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 193520556769312) (lf 1153018271965249562) (lf 193520556769312) (lf 193520556769312)) (lf 3277083)) (node (node (lf 8191210140627843104910) (lf 8043708256622689763380) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 118211393151171) (lf 1022418281489170468) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175145161) (lf 1153024871048380472) (lf 16175145161) (lf 16175145161)) (lf 3490139))) (node (node (node (lf 598041) (lf 139648580960261) (lf 598041) (lf 598041)) (node (lf 16040468647) (lf 8043744288718243676218) (lf 16040468647) (lf 16040468647)) (node (lf 46734814781461) (lf 140747017928716) (lf 46734814781461) (lf 46734814781461)) (lf 2007157)) (node (node (lf 10403111059) (lf 139647037456468) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 9371927891819419615318) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 1153029266276384782) (lf 122610245066907) (lf 122610245066907)) (lf 141304358887615)) (node (node (lf 14698111123) (lf 1144016570537721914) (lf 14698111123) (lf 14698111123)) (node (lf 12819325111) (lf 1022413882368851988) (lf 12819325111) (lf 12819325111)) (node (lf 17248821409) (lf 8117360113933724549152) (lf 17248821409) (lf 17248821409)) (lf 3309863)) (node (node (lf 12013838499) (lf 8855446060660679245876) (lf 12013838499) (lf 12013838499)) (node (lf 1646791) (lf 1130524463889874982) (lf 1646791) (lf 1646791)) (node (lf 1958091) (lf 1153030368875036732) (lf 1958091) (lf 1958091)) (lf 3359083))) (node (node (node (lf 1646761) (lf 1035926879402246196) (lf 1646761) (lf 1646761)) (node (lf 1450129) (lf 9371972912422530613306) (lf 1450129) (lf 1450129)) (node (lf 12618104419557713690646) (lf 990883183660941324) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 7986667575)) (node (node (lf 10256632912558071889926) (lf 1144034160575987719) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925142) (lf 8855464099248444571744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843421) (lf 1153022669609173012) (lf 1843421) (lf 1843421)) (lf 3383707)) (node (node (lf 12684894357) (lf 981902377114878038) (lf 12684894357) (lf 12684894357)) (node (lf 4228259873) (lf 1022421579084578838) (lf 4228259873) (lf 4228259873)) (node (lf 1892455) (lf 999920074293477408) (lf 1892455) (lf 1892455)) (lf 3473723)) (node (node (lf 15369412773) (lf 7896134305132256542774) (lf 15369412773) (lf 15369412773)) (node (lf 13893198019) (lf 1022421581366280248) (lf 13893198019) (lf 13893198019)) (node (lf 16175194319) (lf 1153040265016705092) (lf 16175194319) (lf 16175194319)) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 100066162434102) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 8265123229802647207990) (lf 7046766631) (lf 7046766631)) (node (lf 122609439695047) (lf 1022435875822960708) (lf 122609439695047) (lf 122609439695047)) (lf 1153054011731804336)) (node (node (lf 1216014781417381894) (lf 981886982408585274) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 29140480991253) (lf 9371954909019137376334) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 122059078811660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443580633)) (node (node (lf 2214797333) (lf 819754098831573044) (lf 2214797333) (lf 2214797333)) (node (lf 34638576115755) (lf 124807320944652) (lf 34638576115755) (lf 34638576115755)) (node (lf 140202699514015) (lf 1153009475603660822) (lf 140202699514015) (lf 140202699514015)) (lf 3277077)) (node (node (lf 105014032031895) (lf 8486322028001467220020) (lf 105014032031895) (lf 105014032031895)) (node (lf 11953868501719538221060) (lf 1022420480244023328) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13282160193960348811304) (lf 8117414165925346115632) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3457359))) (node (node (node (lf 1105927) (lf 123155906297861) (lf 1105927) (lf 1105927)) (node (lf 15637881001) (lf 8043708259921224646714) (lf 15637881001) (lf 15637881001)) (node (lf 5839167571) (lf 140754334482524) (lf 5839167571) (lf 5839167571)) (lf 2007219)) (node (node (lf 1187983) (lf 1144027563506122757) (lf 1187983) (lf 1187983)) (node (lf 101716973625493) (lf 1035951066443415636) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558296054712647754) (lf 6789122473134578204686) (lf 1558296054712647754) (lf 1558296054712647754)) (lf 7852630109)) (node (node (lf 7969822190145161576596) (lf 1026920781202620470) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 499771) (lf 1022420479036063758) (lf 499771) (lf 499771)) (node (lf 141302345490649) (lf 1153030366593335322) (lf 141302345490649) (lf 141302345490649)) (lf 3244321)) (node (node (lf 6509830169) (lf 981883680853753908) (lf 6509830169) (lf 6509830169)) (node (lf 8486430125394151096454) (lf 1022435873675477028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893027) (lf 999920075904090168) (lf 893027) (lf 893027)) (lf 3408225))) (node (node (node (lf 1253511) (lf 819754097153851444) (lf 1253511) (lf 1253511)) (node (lf 12819161231) (lf 8855401027962940342330) (lf 12819161231) (lf 12819161231)) (node (lf 51132995510293) (lf 140747554865164) (lf 51132995510293) (lf 51132995510293)) (lf 7852564565)) (node (node (lf 14161240211) (lf 1035945570965700694) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091763) (lf 9371972927815693402198) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224371956933029675162) (lf 140752387686414) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445881521099733975230)) (node (node (lf 102815008776339) (lf 1008919576832639054) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325179) (lf 1022435872601735188) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 7969822190140798730272) (lf 1876195) (lf 1876195)) (lf 3260721)) (node (node (lf 55528894308389) (lf 9371981916323250487348) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270277) (lf 140754334040102) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 999920076172525628) (lf 7584194661) (lf 7584194661)) (lf 3408241))) (node (node (node (lf 1812045835) (lf 837769595309211702) (lf 1812045835) (lf 1812045835)) (node (lf 16174686353) (lf 963883575726997582) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748119) (lf 891809487940616204) (lf 119311441748119) (lf 119311441748119)) (lf 2023607)) (node (node (lf 118208171548823) (lf 1080987064931844192) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 9372026976508780085344) (lf 1515577) (lf 1515577)) (node (lf 123710025195679) (lf 8117414150532183326740) (lf 123710025195679) (lf 123710025195679)) (lf 3260681)) (node (node (lf 103364831690900) (lf 1144031963700510806) (lf 103364831690900) (lf 103364831690900)) (node (lf 3825606689) (lf 1044959918186889238) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563847118798886) (lf 1153018272636338212) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375425)) (node (node (lf 10846928731713944436742) (lf 8486430115492035936310) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14698504331) (lf 124809469427768) (lf 14698504331) (lf 14698504331)) (node (lf 1958119) (lf 1153042464174211142) (lf 1958119) (lf 1958119)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p31204 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10146144f6797e60cec35c86bd1ece139c5278ac9158a0ddc3b98ee48dff1bfc07487db0e3d3a5e257805b1d2e1eaa7b3cc39187e14bc7b2c43515793d8e30d8f618baa3d7e13c861e9ebb012413547478fde1d1a7adc909121a01e27acc6490baa18e42d7861f048e15ca7abc0bf00f13d5613d80788eff1dfc1c04f53827a01e27a8c2791e9f17e41344f4d823604a423a4f4b9c3a196c7a4c5c10d813d1e225839307793d1617e82f501ae04bc0864f439e3617727a0c0c3039e01d421d4f3f82a20cd61a483349e7b0a6414b8eca9dbf1ae43018ede8ef71dec3c287b89e771ae434085fb0db93ce606081ce8f4b1fc43d24f378946381279ac13d0476031403c4f338f0a1dea3e5c7e50f953cc61dd85889e5f20143b88f2d8d9e3cae31683269e5339543fb4f278c1609b41324f25869e3aa2791c447097d3c863fd87be9d931af41af86030bba13641ff83fd1d920ce23ccc7f7100e1e622c0c55d0b013c7e33685ed0d993c7605e80aa9d930a5c7644f1b8bb2193c2714f19875a15f278bc3e100f13c5635e83371c2a0a5c14c8ece8e631fcc3984ec79d2e016a3ecc5e91d8d17463ec85d09e2717d436d4f118bf20992787c6830db53c3633786d09d9b1af4329829705323b342724f098d7a3c22785c6bd09e60574784c4df0ca60ce2378c6f10ff11bde37b87f70d853c1e76585dc9e031af41af86030dc6191c19c4ec78f663c047634f058d7a0d7c30183330c8e1b8a781c349049d3c063d886cd0dee18843fb86c09dff201c3d84ec7898613042e38ec69dfb0eec7094efb8be21b4a77cc6bd06693bde3fc87fb0f011f0e33886d08f67201440486f70de21fdc3d98ef68de71bcc3e14ef7898613042e08ef58c4a1b02779c0d702253aae35e82911d553bc625184749ddf1af41ae83389ddb1a2c08482fc893b1a2c17e4497893a191424b4eeb87f60fdc0174ee98d823b9e7578ee484bf0eec343858f04be108a772c66d0bda1b3a771c5610bfa0eec343858e9dc30fbc73d4edf86be1b7276ec3650db91f5e37b87d70ba13b6e13c824a8f6f1bcc3db4ed99daa1b0476bc7f70dee1ec44028e4c9dab0fac2f886210c4a1b34769ce51097d3b463fd87b29d9f0ffc766c3fd005d3b2e1fa83f1005d394672887b29d930a640174ec78c561b32762c5630aca00ba761c44b0a221392760c66f0d993afe3058ebd8ff21fec3ef4ebb9c321f7275cc5e90d9d3a8e35e835d1d453ade35e8ea29d6b02a41ae82689d67157c73d4eb18d16042417b4eaf9d3e2012756c653093d16061d685809d570d641994ea9850e0c9a753c43f08e13a96225868b0a22042424f4ea382a20ce2750c7b11d3f201c3fb4e9d8bfe085274dc0cf01e53a662ff80029d2f1f6c37f4e95852a195406d82f69d270e341df4e91807608b40ea81f89d1f0b9c18c4e8d8fea1cf2745c44b09bd3a2606a80d30ca93a1e14583329d0b042c345810c9d070a2417b4e138d12384a241c47b09061952740c039026a01e2738c58307b639c273fc667059139f6027839107de0ef26bace7b0bba1aec0b44d73845e08b41254d719ae235d41e48d729ae30f341e88d70883f107c1c883bc9cf71af42ee4e798bfa0fbc2ee4e71809a39c26a3c229044a351a73bc04d046201e273ac60306d539ce1f985dc9ce3085401683c09cdf0f5c20b843a9cdb013c1ed80789cd7199c1664e6982d605b41664e6785760c623a2c7f50e89000e11680029ccb04e40e74003809a075410a4001801a000c000805b075e1be43c7c7f30f1d398e21880789cc31dc43bc86f70de61fdc3db84c1098618942e086c89cbf0f9403c4e5d9cb21b2472dc7f70dee1dc43f383270b9a18d272cc5bf0b8618d419387eb0fe21dd272bc06d09750596302842282c305840b2802e9c3f112c35d8e1f09ca0ff41df4e55900e1dc271ece3d0a61394637888089c9304240dd4e3b876e00ba3b9c80510121bdc37887f70ee61b143138e3a95970c041c149dd821212622f2c995160e27743fb86f70f62201456584ef1c922bc42208e4d1ca217945524e498d7613d472449dd93ba2b2a580c28b0599277632d84ef0d8a1b0419d85e316020d0c4ee8e5383ee0942725c4a30a6139260a98e4b09c2137c1fc844b1c91393e2af85709c8b1ca43f787149c2f1a2c32a49118d760fcc27145e59c9e24447228ae10cde1b3470b85e515e21aec1fc80a909ca108c22883d7078139167278e531c8a2bc2729ce4f09d6385c3158671097e28d42e381090da60d3405481ba9ca305040a98af109d6130270bc6cd0b8e13ac70b4e4f9c962bc42758e4d154a146c570866f088e3902726c5f107d61b3431584be9c97144428a8e4995c22a94723c66f1c85391635d8e1e9c8717c43664e418d9a1e0e2e384be8deb1bd43c14e3f87be1ab271ece190f7938ee3638e398b860c9a71bc3a5005d38d635d844b0a1a0fe426e4e338d76112c28683f909c938ae71586f70fee38a43b986f1101238c636886d30c4216f43614e298652189c7144e2f901238b63fd87729c571dc440283290c5a1b42714c32b1c4f170c3614e258f621ecc37b86f10fee2024711c6c11c4316f43664e1f87f2112c2724e1d888213b425f4e1b871a0f5433283a88eff1dfc70cc8071009385e25f8441159538562718653066d384e2b085ff0426163a708c6850dc5) (ReplayFast.packedGroup 6 0x272100c0450401080e022820283ff01140ff40eb806603aa0f3c03503cd0816022820481d300cc07443b1808e0ec21d7c047075d1c06403870080271f6c009478b8fb61e2a3aac7db0ea91d263ed87488e171f6c385475f8fb61d7a38bc7db0e2d1e4e3ed87928f131fbc3e847858fde1e223a9c7ef0ea51ca63f787288e3b1fbc38e47698f0a1da22e8c7e50ba11f163f287e28ecb1fc43b247a38fe21e8a3c6c7f10f891df63be878c8f771df43ea47af8efa1eba3cbc77d0f2d1e1e3dd87d28ec31eec3b047578f761d5a3a5c7bb0e951d3e3fa87868e671fd439947038fe61d3a31ac7ed0c691c063f3863480b71c0c02d46fb8e02016a37cc6fb00b51bb637c805a80271bb400946ef8dde004a2b6c55b0ad910460278410811701240454e8d80963a327ddc6b91f753e3e35c8f8e9e3b012478e4f8d8ac23e327a3c04f1e8d0cd635e83349e7f1af479f4f138d723c4a787c6b91e1d3a160258e849d3b013474e4e9b80723a6a749c04f1d253ad63028eb49de7012c7794ec38d763b0a745c6bb1d153a1e35e8e86883f013c20f4e71846639c210ac04d04290f0602783c0878b013c1e243bf809e0efa1dec04f07790f0e02783c28dbf1ae436f46dd8d721b72370c6b90dc11b6e35c86da8dc71ae43714e118d723842270c6bb09c1137e35d84de86731af419c44e58d76139226ec6bb09b9138e35d84e283b715940ed43978ac60e5a2c7c5610b1d0436025810c821f012c08741138096044a088c04b022102ae02480aa81e700e4079410b8096042a2b9c55f0ae516362b0858c8b1715842c545898ac216220fcc03b03f10ea601e83a886671af419943378d7a0cda2bac55f0ae93f760248fdc9f8b00ec7e24f1b8d763c6a70dc03d1c353fa61e08563072619527f3c65501c23f8a7f2c44d089e00ba7c4c123006e3e227f1c5d91fc3023c7624fdf9ad636dc1bf8da08aff17b42bf4fdd817e10540454fdb817e099c7ecc003049910462088391077d3f5e31d86430d59022e04580aa9f5b15841098fac9fab19942af85730d5e08dc7e54f318cca16bc35645f78cfa17dc2b085a71e613f4e02784969f8f15940fc824c9b8b37141bf8d7c93bb14144ee4e3f86263f1a2b8c6651c7e15c235bc67d093218f435846b58d6a18dc35b4fd187f6029404744b9896e12e27e7c131025e1ac27e6c6470c7e3f2e35686af027a0c627e4c4b5092d3f1e18880789f8b018400f81f89f87012c02682fc9e4319fc18980fd05ed1fe679087f89f8318f423f86b0900b201c4028ee49f7f19642f186c29f7b15847d64fbb8cf23e3a7dcc6791dbd3ede1a88dca9f6b360c68082a51b6d3ece1f58e1c9f6300e401d8b5b17720a945fa4b01807200ec3338b009f5f1cc40a34fad8b4e19ec7c64fab8b4e17cc30f4f2f888e130274fce9f1e5d1e7e3f2879e8ee300e400b8015031205fc26681688def1bdc3b84fa990061bd41c04fa79dce1b0a7c4c45d1f113e9623e86549f470a6c32a4f998cce3e627d0c17b080d3e7e01d8f9d84f209327cdc28306020b6a7ccc03900760a2418782ca9f2f08645ed4f819f02016a7cac25906713e4e02d8f81012d3e462fc861e9f1f17d436e4f8d8be6162a7c5c51d1e251ec63d888070f7a14c27b0c55f1ec11f263e487f10f393d8633285af0ae12296452803b1ec2186c12647c78fca1f1a04fc041013d3dfe2f6857c8dfb1fbc37e805a9ecf016c7b381e09ef719642f1855b05960b240ee833b0ada1b0c7b2c7c50fe21ff261cc375183523ae09780788e4b1fcc39244b9897201e23fdc13911d51fa63fd87e90c6930a62758ed8914b22947b08f650872190431c8f7f0d62186c2d385b90ace2fcc61c8f7b00f23a0408a8317027204bc1898b6917622e0c01980c90172010c7c582151d2200b45e383a9044230a41e7845d0dff1bfc02d4f8b8d72175435e826704ca0dac0d78c469edb070c7b687289f133e0c0748f878f4e1c6e3fa871a9f0b13b45754f83879e12ba048c05b01223e067b186fa9eff186c3558f7f01863df66028f7d17e53dfe355861b0b7230145f98f7b00f204ec7bec37f17613dee2ea8f769ef3032407c4e8d8262042a383ce8d0e0d3dde024804d04cd3dd605f82688edb1fc43b64f738cc21fae3f887eb0c691ea63f787a89ee31cec388c7f30e213dbe3d48f6d8fde1cfa7b1c7f50e0d3d6609d88eb818201e2452cf650c9219042ea863911d63d6445285af0c3e15c435785730476031401e80790d7a3054431c343067e07dc43148a59eca17547b188a5047616e430f4f658c8218e42db8f5587c61ab2452c8eb049e3d6447586bd182a0cfc45388a51ea93d8e47586410c721abc60a8c0506f2186c5f94f5991d6190435e86391eb230547b186b1180a04ec1bd8bb09ec70c5c2d789ad86860cfc4d64f598c8218e4356813d0d5d23ae32086391ec61ac47b288eb02762ec2475cf650c7219047b186af0b6e16e47ac8bb111d605ec61f4f658c7219047b186af1eca30127b5c7070fea1c9a7b2c61b06fe2fca475c6bb1eca1aec276843911d53d967b284eb156923ae47688eb00f13da602d81e31ecf1d1437d4f639ec21aac61c85a71eb23d8c7b38bb11ed205ec61f8f6b09d63d927b5c6bb15693da67b48c3f08b605dc5b44f6798721aec7b38f69187e14bc276843515c93da60be8b6908ba)) (q (ReplayFast.packedGroup 6 0x15743fd517f8ca6135c19c517d89d645ee36091799d423e4a3d8c7b11f2545de14186770e0145d628786e2a2e704bc08851718ffe1f143044ecd89ca0ffc766516f87761a1c24a516d82ce0ce273cc5611cf145ae70c8f1ea2d313e4745516786a61b3a8b2c4f91f8d458e28d8109092d458636785c9064d457e3438588a2bb0a44199515b89fa1b6a8acc4eb1f261edc40086c6a2af1ae43429155851219528a9c59104da182a8a8c647058d453e0fb824aa29b04ec8a5c0c3039d452670c86cea28f0a3c07782c8a28b164c2b551438cfe0c3c74151418cba0d04361513f8af2383289ec137097544ee0ae9139889640c289bc4ef226b196c36051338bca2bea898c5b91f3e01e2349c69f0d2619520f0c2a503c144be087912d81b6036432a512b87de40d2894c5ff04c9449e82b85baa24b0a341498318a2470a5c19b512187920e2c074910b073d447e2bc8200a23b1e5c3ac511b816a00c402180c90dfd446615f80f2a22f1e5c39751158bf61b8a37dc6fb0ec209ca3bec21f008a00d40e98f6904021c0c3a186ed0b3a078a387c77d0e1d404e1f283e300ee01d4809511380ee01cc25d511181ee003c0ff510f8c060da4370510d86d2073a885c77d0e453da601a85990b263da2884c07700de10ea883c59307413afe2f08ebea20b0f3437e4ef795963bdc881c5e10cba0d0c36150c78512431a756c68b02123ab477642fb8d1217fc109858a85e70bec32382f2a203037432a50ff819203a287ec71d0eb943ee0eb81f8a1f3152425d50f7a1ca039a87ac6650ae543ce23484ba8e970bb417186548e1b1d2c38650f1a12603a2877c56f075143b606580e8a1d7105c24783bca1d31c9c873c71b01d143960048092a1c70324870c0e90e321c943f250df8e061d0a390c74b0e4143761c68e8f0b4a0ea286dc07d21b5426e073909b01f1436e04e90d9a1aa1c4a86bc0cd029203e43948734a1ab3d8c04950d380fe024c0a487310e093cb670c8e551e594346328864305f1433e3148631219b1b3c71783269c773f948558495020a38ea865c23503f13afe75f86c0a1930a0c18082a8a18f19fc17a50c58cb613bc36250c381823992860c1192166033438a872901f13c5e01e8f16a17f02a41b550bda17a2afc2758ab6a17b13bc2768ae6a1770cfc52e50b98b7a1b3a85bcf650ad542d606680f6a167021404e50b188b603a2857c2e702211e1e37d87870b4142b6223843f157542ae7f28498a15303840174e8f87aa3a3a853c1d303c1429632c8ee888f30eac23c50a39d5e1b1a847c291211d428610a8266a13f10fc232509d81ce426e38d8726a1331d9415550978506413a84ac2251d8d424e385871ea1230a1419e8328a11f0d5c19c508d9d8e1eac25550718cfe41c282cc29106ae4162845c21305f9422606b810c8f0718ac3c1508786020a0c16e5085861e41e2841c34906654206407880120ff1b4c36885bd0c421b0283ec33f1c5141c63339070a0f717f434383bb0b1141e61448e7ea0ef196c36250758cca15d2839c6d904d51fb634286030fd941c618786b0a0df170c364506d85120c3c163506b816a025a834c4410981419e301835f0dc50b360fb82cca0cb0d1c1458336a0c70d1c7434acb86862b2a830c3491cf6194419b4ffd8cd23ff282fc6c11d5e1b4282ec6870ca9416e3348e4e8b97172c25f5059867205d419950578cf6163a82ac12b0215414e0fb8572a0a31a1c2c5504f8aba19d43f5504d8cba1b12825c7010fed3bc621f8ef0a0930a1c194504782620442822c3ef0a45410e2e286cca0830a2c164503f8d061b8a81ec349066d40ee0fb8574a073057478a503782ba40c281ac6050bb940ce197836aa0630fcc27a84e2a05f0a2c32a502d90121bc4360502b8bc6196436050238882408a814c13900f13f1e1f98fc6a04319ec8104e259c4a12fc2e085c70d823abc36650278cc61faa811c65b09da3d2c71284bf1012408a812c7bf0f7a1bc470c8e229c83386472050238b8e1b32810c5a52035407e3db84c0a03b3abc361501b8bfe162280cc38d07793fae7f58800a02f1b0c80acf290651404e35690118cce0c62807c39f0efa016a806c5b30ae10e9e1d38e4ea0171fa4404500981ae04bc0855007847e16ea802c23b0631400e37d90018eae07fa7ffc21f0df937166e28db09ffb07dc1634ffb9d421b227a5ced10de23d2a7fcc0fb1fef1c943764ff5811202aa7f9c6030cf21b6a7f8c6031e1d3fbe75086c49fdb18047874feb8de614c2725c4ef1c953f6e30085070db53f1e27984dc9f8308f42dd4f9588823e4e1f584be9f171fdc7bfceff1c393de624b8495089e042a7a2c4f90896137278cc5e30d913b7633c86010db51e763ce87a508e13a3e1c683c084bf17f412f4e6780623e4a70fc6bb1e85385613b8fda93bb157c7e348079f863d122b8c55f0ae11fee3398f188feb013c70f47f38d7a38522bfc55d0afd1fc634589dc8fdf19147e047ed8d723b723f3c6bd1f291f960218f788fc715747bf47db8d723e2a3eac23b0ff51f4e0978e8e8fa308dc733456b8ab615aa073c03301cd15f62ae857c83c700d40f141e5806a07920f0c03503c10e8601b83a0873f00dc1cf43a3806e0e8a04ac0310129024e0188092812f00c404b40fb808603ea07cc04301f103de02180f68137010404d409d8082) (ReplayFast.packedGroup 6 0x1e293ac6970d463a22939c3d708320ef2938cec70f5612b2937cec70e82070a936c0fb24d7445c1d850e78956439c3d3526987c20ea2933ce4f03f1499603e809aa4c702bc049526187be12ea92fc6830a3249027b6c1191eda03e292ec23f00f1481e08b90e9240d496e1188318a4b3063c0e7409d80fa02bc04e52578b5e187a7ddd12d02190ba63728fba85bf0ba416f8654a4ab08e4736400d9ec61d3c00652538d0a1b7a928c85d10b201e2370c6010dc100361cf800d012544160239104a49f199c1458482a49b005c00e80788537075c14d524b802a006c03c42c185820ac432a441d8342107287bcf6321ed4926036806f05be0abc18c5247808e0e2c80742c3856207e2159c0f305660b0c32a52458bfa162a876c11f21d91076242841ca4870f8c0988485097543be1f090ee8dff00cc37f508980fa024a20ec1312111105620a841d0bb91e461cf874f0f21490630086e29fdb14647f6477f8ce20d4c180877f0d9d097612e85dca47f0684844523d88da03e2386c0950e1a429a91dc0cb054a039a7b7c1c31ede12a291cc131090a043291bc757040548d60168029075201d4079523380e201bc1d4802d03f148c608c80cd1eda03da7c3c0e91f0e12a2917c48b01b60432746c0d71d1948b621083bc9caf01c472b41e58432074c0f2522b88423fd2871c11721c548a61ea84212031397e0628e5ea44f00dc1e78ec6a44b021404d5223a4420dd46034be3a4462f8c1bf8bf4a4470dec1be8be0a4430dec1b88bf697b331042bc8bd8a43f0224762521d88da430605890c0a4370c3c8d652198096013486847b188821ec290bc0a3011d485690a8957069e251290ac35106a624ca909c04b01ae3b140a7810aa3e724841a88930976f47cc5db8bf5054e2d62908ce190da1483e12891f7049d48365a88123174d482e151812101cd482608b9207819203da902c6430ca2065c0c882fca3e309645a04f97a3e23e5c5e15203854e429a900c127023e2d7a8ffc71f01d147f601d8250a3f702d48fcc07f012547de2af8565219547d60cc826aa3e747cc5ad82a116a547ce15182a5177147c6112821f176547be01b803517753d9e0e98f66a3db47b437c50f78e3643da8f6c71b01d547ae019803716b947a615f91aca3cf013c2b0856307ae0f04128824f007608dc06291b323ae01e28e3c3d9238d479630d90069f13032c7c451a180ca46828f1c0b500fe024c383c707038546b62af85652359478620c83bea3bf15a45d151dd823203e28edc78b0e554766023804316f5475e09791d58c86193c2b085630936126420b83bea3a7190c32885610aca08541b282f6a3a3157c2b2823903f130de613845d186d473e5d1845d174d47362af85630751472e032806f018a27728e4c55f0ac2401c7e091a8a38b47145cc51c78ac2158c24083c0a38b15e45d251c38b2631228e0c6430ca20d8c17b51bf97862d941528c00a37b0f741d451bb8abe15845648acf0b262b328dcc8091c5a0ca28dbc19105ed46d6600837f17dd2ff65db856917f12fb65d48bfd06fe2fb28d9c13d00f246c611d91af846e09327aac6430c760f947aa51ad846e07e28d5c6610ad20aa28d4cbaf18060dfc5f84b7d985a30cc2368b7ca34f08fc18c51a58abe158403a80730b75468603780c113b9466e1f2861b20a7031421d4e7182b6055c01748cf8c02147c70848698cd2414a177c04305de32da249c4ab0f261eaa178c1310912043a177c2ef0cce0114664849305d63334177804719b23a6c658886919b6386c332869f19ae3a441788ce090d33a6c65880451992124c1758ccd05de21a422e88cf19ad21a60228cc910d20a9466386651d21233e17780471c363362438c6671d35161e1c683a88927011c66c8493091e337a2c2c78b0f55124e17780451992011c66c8e7119c2124c66d858700ea01dc0878029019e161410a45878926336c0238cd9008a33247388ce10b0e4694087458785de011c66c802b0052033c1e085859962011c66c80451992161431b86671c3619948cd8cd7198e11742b488ce8927011c66c8045199239c467082ef0262043c06786671c361a8c3328cb119ae333474882f1998e0a942b4887085df0114664804719b22d3c5a68493026212241ec82ef021e00ac896858707810bbe02582f105de0bac35785831fd1124e2498cc5008a33240238cd9234246740228cc9008e33645a78b4d234e00ac01480d9042a123403b83c0a34f04b40228cc9008e33645a78b4d021e042c246819303b2335410a822f0462332c1b98ccca3430114664804719b2012c5a78b4d05e20bbc24691a107ae3fa28d0c04504263322249c04719b22d3c5a691a7091a46840238cd9008a4674664448d891a124c32a51a7808a33248d3804719b20bbc0ec919d0429469e11782312347332c1bf8ccca3430114664804719b2468c73891a1234b04bc35a51a385e20bac35851a1821e39c401486b5233f08c410a519d8b06161c3564e9b82563a6a8cdc1f91d2208e42c55199852e0cca8cbc6910d3a195278ac15d09ea3c528cac6150bb9464e025804903754646766916ca31f0fcc27884e09d9b194c766518d888e131a8c5c6710d9d46261f984dca30f00a40fc51858cfe0bda712c66f088e38928c1c4c70f6e203c7235181a03a1b328bec44722f938962758e248ff7))) (q (q (ReplayFast.packedGroup 6 0x4e3e30186e289bf13cc0ae84de9ee33dc40e1538d837a0e1a6b6c37306fe35b29c5d09d01ed4e2606580e6935f29cc43489aea6b713dc203855707324d6c0c0538783924daa218c6bb09ee4ba42a184311f8e4bc497583a90ca607b4969824d04ae076a9c2c4b1021214143f892b50ca61134218908b077d4e0e2f5860aa7030d2c9be537f8a8610c497583a8a6fb4d241278275086d4d3e2ae934e8ddf1d5c377537b85264bf27d1c02b005a3e8a9bcc3ff07fa3aac01781eb058d41b6333906ca6ef0d8c845537581c611929b9c3631d61355e1ba8d568cd319a42d85371869e41229b7c36326d54db622586548faf17bc3eb536b8a0a04240da5369852a00ba98ec60507f213ec98e458d8d1216329b3c4c50b9e0caa9b2c5cf06594d8e30283f90bb94d860a09168a6bf084c17a535d8d12084c17c535b81c6119a9acc15312ad4d5e136824ea6ab0d8c71b535389fe054c8c7535189fe4b2a9a7c6730fd54d169a49344a5cf0a34973534d81a203ca9a5c34b09ee155c0c253498696072c078932ea68f0fac262534584a247f40f88436a68707dc1265341811a1772988d31102d14cfe30183651c214cf627e918ea67710c41d45339805605a2166c66905994cde0f58250a66b0afc124533381ae4a0a998c29121054cbe27b8188a65b0d7c77c44df89be194c19b41ef8cd207ba682c45f1a094cae1ef83a8a65319ec2c541ef9c9e07bc2b9515d86ae4572743c35d1d0d4c9e33285a50ae54c9609b80f2a647013c1dc802ea643175c2724ff584ca098c3028ff4a63f084c894508b8d12422a98ed2e509b94c6e22084c4a633012c02481b8a62f0e5422a53158ca60cc42714f1d84ca3c741355313809a3d72988c02708a93b360b384ff1d9a0ce271bc509015206da0f7c1ef1c6d4c3e0a8908ea61b0a441ac8338a6170d4c8c54ed39d82111c76951518c6e4542984c12f02194c1e9838351069e2842983ca5506a62792982c0cf02193fc62818ff0a60707240c253018bf209e430f824b0b22077497c52ff8ce2386472a86cf0b923c9297ec20d03b53d1e17d8e1307b63d1c20f84e2a5f73efc3fb8e551c3219642f19017065618b42e486cea5f3178c32c856ca5ef0fcc2704ecf8ca60a3c76784e4a5eb13fc979c4f325e34bac73892ef89be138422992ed87fe00ba975c45107fa1372974c3f3080d4b9e0f581daa5cb193c2ee4e6382a2419221bc4371cc54b8e971865309b94b8e27084dd0c7a114416381eb1ce14b8637386790db93c9e2ff82fb0426164479352df867e1b0c3fb8e5506a219c479285c920394b363fb85c925994b7670982fb25b70f6c1de52d989e640e28b2c44b22c9432e12890cb049d4b5e0a984e4a03b4074367513180261cdc0a44f698b363da271dc5b72261176e28d8e3a84bf158412f408d8bb60232816c5e120591dfe2f0877ea1cf048c87352478792491a386c2190e190ace09a82b29fd3013c7f44e538696394a2c2c3cb0b09493e35e924e9edb03347b6400d816a003288dc1192235433e2e290cea31717a48c551158d06445291dc121247548f608e923ca4070864901522385fe488a96ac11f01d1436e05790daa23f087c88f41e18446078286ec3471ca50f861f090dc9e9713b47a552b384724aca967c3f5011d0b0e11b82c2a48714f492150a78432429a915c1a52455446609a9118a18f0c3c86347fb8bde1fea875c3d721d542be09790ae8aff19b42bf47e5822e1f923f1c66d0fc51f6e34187da85df0104177458787aa161a467c367119d4b261ef91cca07719a481d501987aa4062208c3d708213a4e1ea8e92a5531814054826a811b44040468168a05b40b48c54eab851e4aa2464cecb1e7a055419b477fa03a462a2b8c5710bc22b022b8d2c9149a0d242de88cb1192178c9678abd138215c47818343158609b43bf8a091d5625b2964c8cb11924b3c4e0833d050a178c55e92c90ae31b942b84f8782463e1a969c55f1ce54b4613c824e8ae317d433c85af0cca495c2b886af1faa09fc71f52cf8696178c7298abca5934b245614f138cf23c4a0e3c1c7038a01e2966ce55064d16c62d883a6a5970fcc27a84e0a5930d4486686710cda4b1e50492c59f5a2afa3bdc77b06594b0e72886cea19b16f42e190cca5831a242c751158bf64454247858e9ea708ec7a94585823a0e2c23683a30b0a12aa95fc57307514af61eb841707854aee343858ca573146c24b45898cf61622387c05900a6025c38783a0a56f02fc20d81a51fe94ad62588496a56715bc0fc50b18196048c85852b1806e1e1437e8007073d4abe7b19262a55b04ec0618f16a55719f424f4e5f847a397a954c28d005d3c4e3728f12a05f1af481752a78c060da436e4e7ba07a39ec952c15902aa3b12951cebd0c194a8631e86450d611fbe24b867d0fde125294fc3d7077d4a762ae85e70fad4a6e2d282faa533141c4af851d1515141e28585030a0e256a94bc8091c5a412294ac4e109c6112c294529383da076a8a2c5df22894a4605d8ff4a51f48bc91f84e2a51b112c28784dca51718fc17b52898ca645b2943c5e122814a163988718a40f032490350ff822e43fa941c12f05ce042a940c7230f5e12ba93fcf6323f149f638a9224a48b0ef492283c0a203037c880526380fa498a800d0010e5949ee0e981fea4f30f8c03c527787b2) (ReplayFast.packedGroup 6 0x40fa9d8c03d007615d29d7c1bd02fd4e961b08f3ea7431a0c28e939f8c060da4371431f8dd20c7a9cbc05d005d4bf60f692fca70b075412653818ffa1e8c231536b8d7605747a1535b826a03ca99dc15d068e0612986c55d0bde0fac2e85271820e113c0704fc386c64c7a2d1c5a305f53dfe36287698ed2200a1c2c64305220d6498681631f86057c762431f8dce0c7c1c293531331396e99d84069cb30cfc1a782870cee396472d86c29d9f0c842ec86549d9b0a1c32d93969c6f0d64766443187a649c21c2c31f0dce196c57a84ed070a27841a1843089f70c04864834f26290e1618f86e715ea13b432d838514fa0cfc218c6c50fee3bfc7d9842515510e161c2834722b90e1618f86e715ea13b432d8a39070a29f419f86c50fee395427d9370870b1b9c18f828b1d462662195c3631e4d0c861468ece863f10c49a984310392196c2f08385067e1b0c3fb8e550ffe1f143fe86e71efe0cac1a6831f0b9e171c1908e3713a60a14196814126d62b5c42e8f2715e538de18f83e9070a196c2f0833f0d861fdc77f87fd0f4613b422084c102824d6a190c31f070a0cac1a68f7f0862072432d85e1067e1b0c3fb8eff0ffa1b9c144830f1d624e041f5931b02820c8471b939f10ba2a429c0cf7f0dce4e8218fc38506560d347bf84310cb6178419f86c30fee3bfc3ff87c50ffa1b9c9c085c906460c7c3f98f27084a2bcc9c293b0a7030e14195834d1efe10c40e4865b0bc20cfc36187f71caa3bfc3ff86e7253a4e049d281411c6e38745798a99253617ac577855b0ba14e961968633050a4e929c0d0c71c3a4d561098af28657196c2f08385067e1b0c3fb8e550ffa1e8c37393550b9e0fa4193832b0c660a140a09381275e274a9c0c5e1070a0cfc32d86c308624d543fb8e550b9e0c9c1408f7f0cfe3e641b18fc327014d567bf84310392196c2f08385067e1b0c3fb8eff0ffa1ffc3e286e726aa17249d993b502820c941b1936b1e4e387456b885d15e54ed632d833f0d861fdc72a8eff202e424431993a5a74a274a9d9c65b0bc21b0c3fb8eff276a4e829d2c4ed09894d5619f85e10d861fdc72a93a503921ffc193832b253a174414281410bd64ecc9aa89baa76707249cfc3631c6e431c1098aa6a60713dc1a593029eff196c2f08385067e1b0c3fb86e7273e0d3c5138f7f07d610945014f7f869e3dfc513539f8cb617841c2833f0d861fdc72a87fd0f461b9c9cf85cf07d20c9c1958f250c66050451393af89da4d6a9cfc385067e196c2f086c30fee395421881c91dfe1ff43b286e727664edc9cf8141064a4ef44e993af27754ef632d8385067e17847c586c2a77713dc15593b981c606029dbc6e7276e23e447a9380a76f0e1432d85e1067e1b0c3fb8eff276b13b422084fb09894ece19f8f251c3a289a9d8c85d15ad4ea61a58ffca7333aac32a485d8cb64e9a218d3990dce217442c8430a74f10fc9a74f47a5ba3d1c97553a58b9a18c4193539fa6e242444d05397887e4e5a9ccc6e7273e0e149d2865b0bc20cfc36187f7130e0d343ff87c5084a259c2f593991e4e265a9d2c6e7130e196c2f08385067e1b0c3fb8eff1caa1b9c9d28931050a0c9c2e78e1ca74b4e949cf53a191f24e829d2c6e710ba4e867cc9380a73f150c27b86e7070a0cfc32d85e10d861ff43b288030dea1fdc4a2834f1caa0c6c1b5937109f637bc32d84ed13a64ebc9a5d0c9262b0e048c7c1dd1e1709b412644fb82824d2a1c2c38526a613ec3738956870b13ec3738a6b0cb6178427686c109f61b9c1c2834d12ae07243fb8eff1e1605047d98e37148d3c2e27693a889f713ec1c24ef98cfe199c18786b29b37355c6cd43a18ad20e8227dc34d231e3c2c0ae84f30a8e13fc27d939d06723be414b8299262a175c1ff83fd1e3a0134017539d807206028c7c6e7231d4c6e2769068a31f0d3479f834d0bc2196c4c384ed08821b043fb8eff0982050419a47f389da4c6a26fc15d07e61fca1c2c5430dce196c1c284df14d64e748c744df89be4e7c373838527494e7e26f83850cb617849d386c110061bd43738a27273e4e829d7ca270602274a9d6c16726190e1637383850cb617849d386c10fee3bfc2128f95148d4ea69a38425148d0e169ac8384a6fb0d7477c506185163bba1c2c65b0bc24e9c36088030dea1b9c9d48385116222cc4f9906107020c049c089b2a0c322cc458833b06864df44d94385a752196c2f093a70d82200c37a93ad07020e1409293ad0cb6178436087f71dfe1b9c296834920c20c0427b84251406324c8f19346a75b1b9c1a190618882196c2f086c10fee3bfc3ff87c51e0641840a084c50b8e1832830c33520ca40f412d887910fa3cf483053a98cb617849d386c10ffa1d94373826d27523c0c4f99357069609344d981dd21914eae0ee824ca7530cec9ab53a78dce196c276918f274a4e769ce83571e154e96535935985220d5c841518fa74a137c9ac918ea74b17845358a27273e1b0c40186f527414e8e4e983471d0e261a9d0c8f511f20d24781937d04da274c1808380a73f23d447c833b06864df44e9539d916222cc218539b8ea6080a9ccceff0bc213b49a383eb06464a729cbc6771cb94e5618082aaa7270134027858e8eab1d54395534788824d1a9c8c0b90df5137e1a484de9b4705748324d579aae368a96cc34925b1)) (q (ReplayFast.packedGroup 6 0x3feaa3fc43f28fd520e0a99030a13b032408b909ca8ff128c23152fb86a24beaa3ec66f204551ee2f486d2a8f31104276917aa86f44dc3fc8e4aa71f0a1c827537f8b26516a9afc44109d245ea961c67127e54976708851702a64c8292bc5e1226d40963fc86c49fab18fc31b935e9e9313b47a44faf9f5e1c6279ac351067e1b3c75790c49dbb4b0c7974a4387d6290a4d7c50b135d29ee33285f50cf229724a9c4f51c6913c6278940f1ca64dfa454c8a912a529ce1ec83c094db19f43594a5d8b5e495c798900d1e6a1aba528c3e524b9290e2f88ed29157147c76e48a9915229744558a6d148629ec3378a7314a2196c7c7c4a3204a14c253cc399281d29ce4558a6d09de2942521c679271e29e43728f8f1e26290c2f18a730b5e21a47ea538f8bc2290c929c36914cf19e49c74a43915629b44548a5d0a3e145c5218a6709d6111ca43917a915722aca4188ab221e29ea4d7c36724a522ae4548a5d0cde29449a9902314cd22a64548a73135e29b433e84b111561ba479848a994a226bc53694850bc64e8453d88a91db250da4d7c8a9274229eca3c89af0fee3bfc70c8e4d14ce46262258511231126be4d78a50a8f351fc275947a935f13bc8629137205617845398a790b5e0d0c4d749ef89d640aa454ca431152522453348a994a222a4a3c947d13de0d4c816548982a638ca454c8a9148540b63698f4b101122ae8168a78915322ac45483b582121a2c28d860501520d8c0dc94892916081ca46916309320ed432982690faa0bdaa46c13b24f1522e1b192a8a91302a430280c104d140b62f0902ca2cf19c48b3502da05a5214528502d896240b4a43c65b14a140b69d08a7b14f2521c4f7947906a640b2a1bd43714cd521ea058a671db21094521548589da45945335483863e2942a40c3f327f951fe27384eb1d16299aa3cd47914f217a4a3ed3a114f551ee0a98a66a8f34e8453d85f1084e290aa3bc9e320f6279aa3ac6790dc53d9e10c8f66a2231ca43a99110a8e70444085867d225951c6351847f0ca951be6d58cf508ba369aa36c34926f951ae1bb8dbaa6fb05449be4f3d9dde194479e9298a8d3111c7c94f65a5f23d948154f819f0247ea713c33f1c4d519e13c9342a87b111c72c4e279c5a1bc47138f24a5331af49f243a187a20e82283c50725314d8e35d93629ce71aec739505d8cde50f23dac6bb20b90b0e0eb82c28b7f110427685cb0d9216fc2e087eb0f6a3872a32c5030d061b6a36fc5bf22811b6e36d8e750dbd518e22c8d0aa8c302a40b2545f8f7e14c2a2ec5eb0c11516e2f38608a8b33bfc9de5457822e426aa2ac1530365426e064909aa21f142c887545382a650aa80ac33f202a1b12a1fc687287d514613c8266a19f1db4867544f867a0aa28fac19b23e93d7e2fc8f5ea89b17a4304544b8d7615842ff8e728eb31ebc3ac515390d2454c8a754498bae101a728ce512879511e7229224a88b0f4c37e54438bf209e413254418bf2099aa1fc3bb093d50f62f886cea7e70a1c1aa93f2a8771a1c2ff858aa8730344992543789e6501aa1ac94720f6254aa19c14f014606daa18c14d020a06d2a17c14f030950b6095810ea84b112c8c4501da19a40722e2c4410b8941762b0905ca2bf17fc8af5149803a50923f4c3271e521b222e2c4ed0fd216fc2e291490d811dfe2f4877ea85713d40c254298bc21b02a13c40707ba10eaa12c05f01e5508e11d8e80a8430edc1cb5099a1321ff282ec44b20b9172e3fe87f70fd63bfc2e5506f9c5a1bc48378326a83f17a4816519182a61a1c1dd916f1d1a127a85cc1670a2246423f4c7e90fd620243fe90b8a83b17a4760541b850a0ab2a0cc25d02c9505e3da84bea82b02641354f438bf21aec7a152ed815206e28c4c4f523111396329936907fa139285cd0b90d81137697592ed09b9458670c8e5522c1504e0ad83ff09c950461068f1c9e933b443788f490fe54a361f9928ca81f13d4974504b850a412c8a0531b9d424c6aa06c0bb0155502e345844b0212144424c536985264da2a04c36b280f054c745540586a238aaa01c6830ca90fe61fc851509c13a2e2888e8a856b0ad432a540189ba05d427253ff8a1e4cfa9fec44b0a1e1392920c513248145d63419174a60b04ac98253fb86ba37c29fcc16d037139261b18e48a7ef0cfc1a189aaa7eb3444702845d1bf14fce86692de9f1b1a247c653f182ba4b2a9f7c5e90bc240728a4d1490fed4fb61b18e82a7d71aec2fc8e72a7d34fa44a74e519ca23e4a867c77527d518d686786350fd63ccc9f5c80b22c1433e2e690cea7d30d444c753e79bba374422e8d00a7cb17e42ee43db87b6125a9f1c63d093d4f8624c8497089a0efa918c0b124611f5e2ae83eb0fad4b9632592e4a7bf1ae49eec6030bb9384628b8e10a7b71ae43018e72a7b310cc1d44f0f8a1e3c3a7c7c68506ce3e3a8b6c36122d94f5e0ee8250a7ab0d2496853d3887e39629e8c34b25a14f3e28b93cd82a64b2a7a1c3f309ea3d0a94cd29912be14644bc52998a3e4a629e5c28b068e4efa9e4c34b051639ec12881eb119138461b38e10a78f06c436c81b2a717032408b938a9fef3fdc07c53c586d24f0e28f92409d630d9c75853c18276073a9dfc35f06654ef62748f94a7770a24078830d05914ede9d0898ca76b1f143e053b38eea3c9281fc60306d2) (q (ReplayFast.packedGroup 6 0x40c0d48fe2853f157c2b0829ea24f139c27584b715dd3c6e2ec8406897308e492a83e7224d12de2b285631e350a7e4ed859313bd077e2af8561236e470c8db921b061e0a7c0ef86430c7612dc25c86ad063e177c2b091bb138e468456644b98d52470462444b78622190c32886490abe158431d8909121a2c0c564831f1fae12dc25884b91fd22b7c61883ad085e2a8aa27c285289d0a7e375829ea3932d5c22e8be6853f46dc2af8561053e470e1f29006a343179c88187ff0f8a1196785860a853f077c2af8561053e2be48e18afc853f46dc6248fd703be15842af91c11606166418789db121a242490d8bc5044a1284881865d0ffa1e8c8d08e3f09662b7c8dd843f10ba13bc14f8464a343157c48580ad23422ebc0df8e671659470690d8bc50ad24b2461351b78c86194431d8b27234a46dca6191c10d6252e41f382f505f2531c8e494c98326073aa63c6430c761ac48d48541188953162a686eaa987157c2b094c180e201bc2dd51c183be47042f386eb0abe2c9c8db81df063e2b242f085910cb253043c692f903ba092c19d9171294553063fe8fbf29630cec12751c18dd6158418f8acca36f15842af8b2707ca3f027c0c31f15913c6e7388f1a988304ec05d86430ca2073c0cb91b6922f245c0e74bc1a36a2eb2593c6430c761abc35986eb0a7e52cc6204b07811252c2582c0cf1fc527865f18b9f173a0de45cd49178ba60d8c8e0819104d1077e48c81df14fa24742e985d90ca239ea0efc6430ca218ec0ef8917123652e435882f505f20f9c8e4819313311dd69a787749237190c31d86ae922f1bac2cac31f159d077e0ef830f13c1077e14e81df235a09420efd4bd061e486c189855f160a158458381df0b2a165c4f0828504760bfc19f8917123a246c48c85d90c9e3e04593816d0faa138c57a94c107ba2ea65e0856918412c9e2af8b050bc60a1433082ff122e247448d89190aca158ca61814102e239c457a94c1164e1b245b08ba9016a1fdc08f8e550dfa0cb438482450125530648e89192981530e2af8b050bc6198448e89190bb2193c0c084e301c62bd484c94c189d610dc57f4f818bc6164433084e702f605d436490990ffa1d948d58c3b259252d47eb4c3b97462c845c680b5023e3e020efc9e10476247448c827700f20f1c1f2855f160a198414282ff067e178c48d85d916562f0c0ef8c3b175a53045b282ab02fa1d9c3e3856b0732101a61dc5d90c9e05ec0b68c3b09c62bd4275899903922bfaa60c11f016a399aa5fc00925a952f690d824ca9771ac41f38fc0a43f035c90f54b98c86157c2b0863b04661ac4a5bc3e70b7552d637594b3863e46ea5f2cbf717ca0dfc5d054b18ba6081c13354af863e1baaa56c5fd07764b02a55c3e3087509ee13d8f909eaf0f8c7ab4ed98bc23b62a54cea12189529e6d78df106ee35ea84cd0990d91529619f86c6a2b70af418c4e17a6d2385a459c6790dce456a431c8b3114615242a888631c16209c9a994a5113d4aae027804b255522ce431804f009622cc44f94a72557112c95554a78a5a2262977c68308964c828b5c60107de108a459c4eb10c6013c02484a125de22541f784230a6218042fe87bd22d622ca977c4eb10c6128429883eb009e012c3df87bd1da238647c98f231c9a10f444d88b30d06127a8becf1f115145ae8b588a89133018c02f84ba90c7218c44a92ef00be018c25d851b104d218e431865b1131218e9778863114f228c277889890c7128497788a3114e3fac33286c10d8a178445785af10c615ca453d17d0812017497780630876229c0268fbd294e22a28bec8a70bc6196497788a32952226c8be889f0a2e209aa54c50f113251e444f54a78bc64bbc45188b31e3e2024378913711314bbe977889f09fe209a977d4a525dd1a062fd8681272552962768898a5df52949778894a94b209c285850509fe22cc44d8a43113d4bbe284882682c34bac0b092eea82b169c2c45255807649521fcc4f307f14c86025804f093d45b60b3916d0c8e194c99053fd88da34ba9ccc37d06ee372a101c2d5040541560679054a4ef013c93b4f3789de3cda19ac15d066946462259190a6ef07eca0a536f825e48fa6e7c5ff0426422c0ce826a99ff373c67f845d1bb141760a0936ea04f13f497947b58fea1ed476183ff09c93b3e1eb83c08b0319cc2c04e2f8cce1aec2ec83ff27311f5e33386bb0896143c3418ecf27f918d621f866f0c691bde717905c8c63110481340a587f60294211462f82124dda192c447269e0c943eb46298dee0cb2311c62f0c4618a43188e5ca5bf196496f518b86aa462aa51c5e10d8552863db880f0f723ccca4943918b1e162c1c892da852f0a5c19c45818bde1602261c3eb098542962f190a4a6db1aec9b6462b8c6618ac312833f259b0d4480ed0cd203a4b343614dcd8cce00ec01c82ca84bf0fbc12f4cfd99fa117c6e6549f92764ef449a5321a6421b8a263c633098d35de6bd86d91aed42de2f190b7293552762f19478a5230cfc52a4ea583164a423fad40b1d4a0f643fa549b89da40aaa4cc33f06a23e9aa4bc33b25a1390677f8e40a92b050483247c386a61f0aa49c3511e55524675786d2a91f1f1c980548d8bc644da84fc4a3213d522e1a98ee5115152262768e1d0f6e4202795c6d30da2172479554878a2e4e7aa42cfb309da) (ReplayFast.packedGroup 6 0xb545e68d7304292dde0b1830117e92d4e025804d16a52d7e5af834317112dbe2f3860a96c32dbc5bf857916f52d7e08185610c76058c32882c70006174c2af8b5f00c6012413382791f822c9a5afcb5f02c619446e6863b228e3b140818561058e000c16485d91fc6093c90b825920aa2fdc5e782d516ed2d7e0b186511b9a18ec16480d11d8a040c2b082c70006022408185d3254a053c1b5826a96b741545a9cb7505aa2f32581c50520a91f3e03a80770631167e5d28b990af22eb2230cf851585115e5e18c4882c7058c8e683dd02c73e240b182bb2359058e7c4833b02c641ac17f81030ba6157c2cf890d1466115c07182bd0f9a276c11d82830c3e1ba457c91270cba3dfc1554457a36e1aa48db81030abe167c51985611606242c8e2906b1f2e47bc7c4833b16b6058c3038ac9063e2be45aa8ba916c22d7c2308457218a16843fe87cf209e1d141418b5296c3117422c84a716c21e1c0e0817b16a12ea65aa8b5d183e116c0918c210f0e07040bd8ba296ab0f441e98c1e96a72ea45a981e517aa11745aa4ba9977607945e8459fa36e2d6c08191c529963e245d487cd23762ef42bc83cd02c6181c2cf47cd826a456a2cfc56102064714a65906b1f2e2b34354859f177e1f345dd870303a608025d4d1cb16b6040c8e294cb23762ef42bc856120d6058c2e9823b0c3e2b3418f8afd079a01147cb91ef1f121aa45df84ef16ba2ea40ba817b1875472e7c491c98bb205f420351c58ac215948cf51bb82c615842b183d7084e0efa5decc1d0ad22ef28dbcf8920d6058c2e9861f048e031411d81030c86404c2af8fd7027a302c7ad51b1a3d209425c4c879067e2e225dfc56916a72efc22e8b529f134b440b14edb96422c9422e8b0a97872f742bc8c3096b741ac62486a9020646c45ad807506320d2c5e14c3582be3bba5e1d1b102062d6c03a831900d6018c8358c35184a058c6088edb057e46da5add06b184a30d41e7803702c6181c08185610aca08545ed80451f122d6c19d91bb0632456c14e82bb16ca2f0c091845d1ece23540568078a37701141e7803720d60bfc081855f0ac2045409c8135025e2eb45b28b7f08ba2b245668a1103fa0b5c9c88fa896b715840818565042a41ac7c48c1123fa2d6c09a91b796ca11748e192909f13174c024945096b747f403c827f049d058e0b191ad053a0afc8358b5b184a2d9462486eb0d5214b461a83cf0246117494080ea96b7058c8d682bb007615845ad94b518260cfca5c8593122a470c4544b5b82c600ec8d682bb046e46ec15f891d238629f418b833f049e2d6c5c8c0c524f1058e128816320d646dc0ba817d0dd61aa429694b3184a30d45c88f8916c946de0b186eb0bb2157c2b18e5a9c2b473c5a84c0b9892309c2b48bc482c7058c2b081030aca08ec10a906b0abe31246138bc517ba15a4581857923ae30c2484d1df1759058e83581030c86174c2af85610ac631246138bc50ad224245818fd7027a404c70a8e7717ba099c2bc91e11861057e0af81631d892d6e6058c0908ba2d6a835d06b236d2fae8e48beaa387194492a48b1869e22c2835c43520d546de2b0855f238546d62af8561236941ae2b081030aca08fc10a85d30abe41ac13291b587ca4792835c6a70ac2040c2b2823f042a174c835861b04ce46d40d78c44a36b174c2b081030aca08fc10a906b0c36099c05f85b70d4e1aac8da91d5188a106c29451b5825e493494151a1832e3992835c6a70ac2040c321855f2026401a73dc37d181131067b1906a986f0d0c19f89b29713174c2ec8651136621f473d41df986e2d9a081c1df0206486c7ce4b878aca158c0329396960f0aec1274917970e2e241bf8b848207077c13c810304990e1659a8b3d06f62cfa081c1df05f2040c2a98b0685f3190c31d86b30c2e1ac2081c1df02060e14321863b05f21abc30e91b4870b2eb417cc61b0c2e46a2081c1df0c86158431d8591236e1acc35784a10dd20e1430e891702060be457e8b07173a2e6c1bc8fbf10021bcc29b4b0780760f8c90c86430ca2030c09d8079045a468417a42f983be18ec2c886430d661abc37481030076486462083e30c8619442af856503f23a448e5807305ea0be4a6794c92389040e32185910c761acc1f181df0d5e1874328855f0aca534c0fc8e9105f2533c321865105f20bd401d92190ac22f245838103132d534e32185910c76077c357861d0ca2534ca6bc34b05912f26a6a837f17d215e45e454d5979615e45fd4b078c86194417c92190aca158c58380d7005d534e0de82c513c1245e0ef86430c7616448db86af0c3a1ba435994d3018604ec48b54d383be190c31d8591236e1abc30e83850d664b245fe91df06fe53465da856917cd533e2b0856309120f02a66c0c12991532e5d9856917a10e168db855f03be190c31d85910d5e1ba457c89090d6652f41c28a77067e486489384a1299614c2893c55f1212449aa65c55f0f7e1bc48628ac8a97b157c4c951b7a36e52f2a63c3dd2399475e2af890d1212031411d86430ca219242b0863b07ae3d6c7a991d71fd152e62af890d1212174c2ec8651067e39ec53b4fa99f523efa92ad2a5066d31061a58c40a1a3190c32882f704a643428efd1df172d310677c830f04f2194431d82c913c231048a391c182d63f8a8dbc27903bd4686a6482f88207))))) (q (q (q (ReplayFast.packedGroup 6 0x194431d824723ee302459082c906f60db40578ba3184e305c5a081330aae065c79c4769847a18642dd474d823e039a3a2d1c50b422fe4181c37f17cd092e10e82d503fd068e0a78ec482c748849118bf482bf00e48e041038606057c1a681030e9a058c2d0824c82c7057c1a685d30e8a09ac3ae83030346058c328824b10b224c419c8301243e2dcc16b8bca8ebb174c989474d8ba6158400191f704c91d160af81a30e8a0d3418181030ba615841a789b306861d347ec82648e8b057c1a686511d6d0c0e0b186511b9a057c1a681030ba615843a2800304ca09ac13c80490606469472f474d8abe29dc32c85e30ac222a4136827914fa164c2f3860b1d7a528a3a2c1630ca218ec1658dcd0346057c1a681030ba61d3402685a104d21e2419c87448e9b058c328863b059637340d1815f069a174c132826b00921e243f3874581de3b14051824b869e255a0d1c24b034609e4181424b8206068c12586190dd60e1618f8a1084971d340d1c5d3070a040c2b0855f1466058c0af875d069a099400187450c8618ec125833b1f7e200437986b316b61284516876917c20dd40d147698206058c0af83850eba1d145ad8a2d0c8618ec35984a10abe28cc2b085d3069a0994001824b06763efc40086f306ee068e0d185388ebb30041b98bee870b057c1a681030ba60e14132474582c6057c1a681030c86174c31d8265070a1aba0afc1030abe057c519875d0e8a1da448d85910f751d76081815f111e224419d875c8e8b1da40b186430c761abc3b4861b0e891da6081856102be28dc2af8a330ed216443c3833b0bc63efc3ff87c510f609b430c8b6f147121ee081855f02be28cc3b485910f0e0cec3ddcfbf0ffe1f1c9d592f88f0f1da40af87870b22040c2b08a370abe28cc32c8f6503ba092c13686191472179c75f47878ed21644081815f0ac228dc44788910abe28cc0b185e32386068c4f98a2d067e301c7df836b0ffe072421287c513c2280c13686190bde182c51c4769820615840af8a370abe28cc3b4859314721ba451687870346040c0af855f1466178c32c86c110021bcc32181630c76158451b86b30942164c51c853904f22f8a3c3c10302be158451b855f14661da42c98a390dd228b432181630c761acc250888f1122193c32886490ac60cec7df88010de6068c29c8787037a000c1238bc917da0f641df94cf02fa05d420c8fe68347040c447889103451e1e081815f0ac228dc2af8a330ed2164c51c861d04991da6081815f0abe28cc2f186590ed20cec7df87ff0f8e4be42b581dd0f0e040c2af8a3302c6194431d91bf1ef626823c3c39923911da6081815f111e2244608875d867e470c4f941a389ce13ac25b8a2682bf068c0af874d8e8a058c321863b0c361aba3a2c1630c86157c2b0863b29761aba2d0c5610aca08bc10a41e78b4201342e9835d1eba16820afc745063e068c136815f0676157c3a689c703ce2b223a6c34b02bd1d160d1829f8c3a1baa0f3c3011f51068e0b181030ba6193c32885650ac63ddc3ae887b03ce1da414f836b0e8a099c0d18197014606a48d48bc1005e03843a6831f0c2e1baa3a6c0ef138d1d1608185611fb10c0e0b18b26853f057c3ae85d31eee19440b1887b0b420a7a0f3c1630eba174c0af833b0c8617642af863b0b22246c0f386b309422d6c181834713b627647df88010de614e427384eb26d6274a2d0c65118690c0e0f3875d02be2d4c1ae829f868e24c20f3c15f0eba040c328816310f6277c5828b89053e079c2e98f7706062fdc1b58b5f02ee2e7214fc59102c6190c31d8b7b23dd079e328816310f6277c5c48103160a164448d86430abe18ec0f3829f17c208ac35992c929a22f9c1e894b51216181c374878703822be20f3c59102c6190c31d86b3259205dc2c8855f1a8e24245cd8b971746242c1e881e70e9a1d143dd86f904e216824efc59102c6040c32185d30ac2158c31d89df0d660f8c126800304ce099485f836b077e065c5e4859e90f7373443c429f86fe02e4114816316ee2dfc5fc83d1171221ec14f86fa9713058c08186510c762c141654b7f8c86164431d8b7ba5921aca5bbc6430b22058c31d86b3259247225bad2b10e112d7e0b18119023e2dcc5ac80cf033e06a401c8fe296a706f40b18be4960b174c7bb864f0ca215842b2856300060b14133826506d6028c0d481a321511d765a98643160a058c31d875d0d660a0c0af833b06022fdc5af8fbf0ffa1d948d592c917f12d7e2af8a7706ba52f248dc16312352c162c88b528f1300e42b285630112034401747698ba609941c28c188ebb0a7458281630602300c0b1830117c216445af86430c761bac35986070602057c141833b02c6157c9648bf916ea198c1e8822906020a0c7138781070602e4139875d0f121da42d04b7595921da67df876923552d7e18d816302062d4c1808bf706d607248d48b5b8dd252ca5a9c29d160b0c040b18c0123a209321c2c5610aca08cc10a415f96be301c0b18bf516a60e140af8fb12385057e081816302be2fd45a988792385057e328833717ea2d4c2b0863b1b9a0b1c164815f00062d6a1c2cb7716f62dd40b18bf516a6040c1b5819f032606a45c589e1173e0e14042825301622f3404d87150e8e2c148fb90a717712c16328863b1b9a2c141644b7b82c62fd408185610aca) (ReplayFast.packedGroup 6 0x39dc17280c51ee9057e025815e923702e405a8b169217011c0228bd291233dc4912487b85ae09645d04859847e3a023f3c64f0ca206440c580e0834705340d147bb8e16498a02bd4c700ad1e26321863b0d65186e2af85610c363f023aec2eb23891c1e36c85268dff178c32c8fa686130f64a6740c781621c1c931405780ae2d7401c8c230dfe1d7460f8789061204ac067848f183a011c1e58f1b02e605e45c68ba316423f8c0938031016a06ac8fd810b0e121bf461380c717f247a417586a71f2d1e26321864f0edf012c027849a8ed3033407c475d8dfe308c24283088dff015c5ae86ff260a0c265bc8f1b00ae2d740b98179171a0c245d146ff9846015c5ae80390bb21bfc025812b019e48fc0d58fe08dff2de43ae86ff17191d76611805716ba00e4068814f034e1d7476246ff80ae2d742ec86ff0e8b05e420346ff9746176420383098232033402b8b5d02fa3024590807f23f61c2438287290e8e1cc407b8147059e0cf41bd874517f22f448f490a717750c0e1f184ba82bf033c762409f8ac2158c7674057813e038c328863b29ae027c5fc805717460c0c02b8ba3013e2fe4184815f16810c261ba8259182d057e02b8ba302be2e34065809f17f2048418480e70e321c44168c0b12449015e04f8bf901861bfc02b8bd10b42434409682d1039e065461146ff82be2e34065809f17f2048418480e70e3e1c2c5f387bb16410c260af8b8d013e2fe4063812101c600cc321864f0ca219242af85610aca158c31d82a5177600ec16481f923a23f147488be700ee30945e88b21016e01148fc87090dfa44143b78c1d23c23f9a0afc15f06122e8a0afc09f17f20dd41bf8c1717ce094c02b8bd0818f157c2b082170456089c6128be70c360f942dd409f984e031c5f386ff174602e408f878902be00cc3538c250452027c5bc876f1d8e1eac3548c1f0ed2308422d852f095d1da65f381751cf5027e37f8ba3023e1e2404f871b019243fc073829d235a2eec1538c0902ea308422d87688eb708a488246ff8f120c262ec816f080d0b462ab8c26818f2c8404f8f630eb6031c8448b40818f1d6c37f91b5184a1e2404f871b00920c240448bbb044a1f9c5d1811f01ce031c0648ec516f2019c0ce876f0216095416782d117a11f9e8da86430c7604e40c58f390aa6155c356475b8dfe03143c4809f0e36190c3278051016a02bc0738ba31682031c064813903164adc0448b791e7202ac08685530832125237fc789053a46b45dd82a718121bfc05a816d17451bfe04f8f630126002437f86a9184d1bfe14e91ad17760a9c60491b5184a08943c4815f183e2d5409186ff08b61d6a3c4c789013e3d8c5c68b2101961c6c3f380e68f13027c7b18b8d16421eec3c48be68fcf01448fc47bb816e47e23c4c78917460a748d68bbb054e302409c8b8d1642027c38d8f6304760c648fc80af16820954902817b1e7230842a990b1183d1e265c68b21013e1e1e7b191fa82bf01140af91c517a11da63548c1e8e9b032c3a6475b82ea3082184c049013e3d8c01d91ad053a2c8487b91f9022e2e3490f8b78813f1c9c04f83092389027e04f8b7901921d6c39383e307ae1da460f4011a23e15e400883b08eb7027c5bc87270192190c32886490ac218ec3ad8c1f23aa3fa43b4d23d18391d6e04f8b790e4e04f43f2846918461d4629e84ba840b11a43f2409f840a305c04f8be7164247c438983c7815e499204fc5d304da099c05f809f025e081460b85d304da099c0d481110216008c3b48bd1043601143ad80330ea22e8c08f83c70df11d46097809f040a305c2e9826d04ce06a408580230156044432187508ed3190c05680b901562e8c3a8c41b0832073c2a98f78878f157c2b083c70ede3094803860704e508161a685d3040a09922aac191039d08161a6812f17a2011401986430ba6081408186dd0dc61a9c3c48c25043e4b8413581ab256e3ce461d4205984e08ec1a6812f013e2f440228751006615843538789184a0c64354821f183e048c37c80ad0aaa418c60e8579040a0d5445445558ac2158c1eb924d077e4aa4085409f97a2155410f809f184915561678751243649ec5dd430985d60b3c9048b7882bf01140218bd105d62de204fc6a7184d015e613830900ae0454092812902362e8c60f8b790aaa012c067815f03223ce202bc787013e015c10e8045164200c437c86ed1ec61c0c0ff800b01250b460228bbb23de074c801409f861200e42ec82cf05aa0b445bc8c170096033c82a8ec50352067c0474057843a157c2b083c7184e1e245bc82d50ed21e245bc805700aa0f1c6128b55079a031430e8551183a10ec20484191682027c888871486130bfc164830905aa2de45ae8bbb054a04848f580450f0e309c7b387898abe15841e3876f0ed230923b7c3c716aa0f34a678c1c8593194431d8247059247da184cb5d024208745dd81d3054a07fc381876f06111e1e10e805500a21e1c5dd81d30f122f9c3dd87e717461c0c12581ff16f20b3c1688859025a305c06780d7299a064c5ae8b8d0a5a0444234923b0e461ebc2568553183d1f9e3f38b41015e2c8242cc2cf05aa0b445bc8c17025a064c08547e78f762e8c3b787871776014410e8259182e0b441b6830918120a940bb8b5c8f770dd405891f1182d1e1e3c38be70f1302dc590478785fe)) (q (ReplayFast.packedGroup 6 0x3ee441140658cf20194833882280cb1b6419a8822802f019c032806b0c06005445981cf0636005c3b8881d0a1e183a40ec4ef28ea0d34a12881c8ee30c6c0338065039e4cfc9ff860f8ee20cec86288010de6392c41a40178c0622cc4204015802e0054035860f1f7205a40338065105214b40e7939d09ce3fcc3b8833b0fda196c36287f71dfe395441d8441097e173c42388229053183c035882911063e7c4774883908219e430186dd069a3ee43f68ff1104613b440ec33f103a3b3441a48298c1e3ee43f6882911ce220c44e8ff111b2214621f865b1cb120a6307806b1f721fb433c84410cb613b42f0942928f21fdc77f8e55097e173c414833f108f3c9440e482991423f6c449460f80d61b94428806b0dca223c414883b0d7200ec2f08f4b0fbe44ac73c855f049a212c423826d0b26183a447c03b007a223c32d85e128f220ea035c67900ca01ac1b493c5273e142c174843a9163196c2f09478911f23bc32d949d20ea241a43cc5e1286d01a646a8b0d10f2019c032803b007a01a4035888f20ea3d6a447cf9f1232440c3fb8eff0ffe1f1401d88b1111e3c2c47a48b1868600ec18088b11e163ea2458c06700ca01a403588b128da494247ac9190bc200f4489860b0b8e503c70e88f49227164417d8912962b0fbc21d4b0d80762c261a5825096030eb47534345868a2c02517c07d015e286686c9264922724642c98912923719949d8488b8d16199c144936c91131784774474586a21d1243dc3511dc91d16276833f0d9e3abc83b4721809a012c329864505f9168602680490bae09aa1d7c38b00b61e5c87983ae83c30784390923a83bf3c7c757948c80a3015c1cc81de8073105c5bc400f82be014402b8399123602dc01c8875013e003c5f48b9b16e20b2c0bc8b5717d60324890400f80722c3448d80af02be02b4444800f059e168450c8b6b166a21ec5cc400f8072246c057815f00ae0e642ec800f04aa2cd45998b450f2a1d14598479588ba481a007c8890c3600e443a809f161a057c028805500a602b402b888b14322e9c5cc859f174a0e2c23683b124da1e5400792369433186c7eb8e650c86174c30e91f5273e1baa445c8890c3600e443a809f161a246c057815f015a190c328856116d62ccc5b091a11cca0bf40cc8b7d1431222630d80390f1121d6321864f1612126a42fcbdb05aa300201ccb0d123602dc05780ad07c62c5401c8b3b16fe04ec321864f039e06645174039923602bc0568b0d162a00e45bf91c7169100e61f1805710ea00e411d885f009a168412a8b891d020b3c599803b16622cdc9c59207054e117c59f817b168d217e09d81cf0c360f8c5928b1710bd00e643a861b21a216845b08039167a217e5a58b430af22ce201cc5a10ca2157c01d8dcd00722deca6a886f0602221a01cc6511b9a00e401d8bdb237e300416a885e90eb186c1f186510abe158458e8b1f21a2222c59e803b0072240c6e6888910ea46fc02b83990ad2532c5fe82d516d92cf6024861b07c6190c31d8f590d5e04ec1f186430c9e1874884841b145f127c25d488ba1a2015c2af856116662d2c59c8b3d05aa222c51788890ad23d6411a8b36963b015c2af856104aa2e245a5803b16392c7e09d81cf07c62c9430e8b1e964b174c2ec843b23ea518258fcb1716992c764818569166d2c5e0248f9f1ea52c561f18b0d123602dc057815f015a2cd45cd8b15083610ec30e8bae962b057c5d54b0d82be015c1cc85d9080e153c2a68bae96130f5c8ea491b82be2c4402b8399123605e478d491b92362c8c04f80570732246c5918b29238e3b6c5858b0d08d2032402890e092372ca40af8b11162a2c240cc891b00a202b42a293c1161a2c2c064805707323b6c8904b159236015c58683990bb22c54203815f162202cc58b8b0b00a205ec58e909b053a0a9c8fb8b12962b2ca40af8b110a8a11a42368b2502760c0a48dc15f162205e4165c05707323c6a0afc05500ae02d4058891b1612186c12a8b2b162a2dfc591838b0af2057c5868b8d161e03341658b1f0762445c8ee4b1f96fe2c8c234846d16522c9429e899f87c644f2165c0b502be2c3402a80b11612246c12a8b150c362cac5bf8b230af22c7c02b838b009202b432885610c762c2c5c5846d164a0f8c7a982c916360b2c8688b13054a0b544cf4b8da56e2ca25c5d26b0fc9057e05a891b0c362cac0588b0904aa2c545bf8b230af22c7c024921f02bd2c7e02b855f0ac200ec5c5890282bf02d448d80b11612095458a861b16562dfc59185790ca21584587815f163a0cdc454831d04b22c7a5c5c5691625057e5c5803902be02d448d80b11612095458a861b16562dfc591857900ae091c58985690abe158405189909717246c9d78247016a246c0588b0904aa2c5458980570c362cac2b48b7f164615e42af8561132206ac5944b89809a16847a990d096bf014402a8b5e96ff10645bc4b7b80ae0e645de857929952de62b08563253d186e1f2861a96bf2d7c07c4b7787160eba5b7d00101ed2d7e3958793075d2c1e114822b044a2c1c5f04b5d9ec61c6ca5f809296b702d4876909323f12d561e68ec6960f2ed458391ac96a739149044b41a3d205f41284b27a4fe1be2485c90b0eba476217cc55f0ac20be2590c43929852c1611f8f1685f30be42dd49df8ba615842b28231042a) (ReplayFast.packedGroup 6 0xb1a407c6650d5d1dee407880109d641fa319c633065116a62d485a71f5a51da2d4ca4513e23bf452f449589da0fac41d93470b861dea105c20b0b523e32108d07b295a08cc10883bb0d1217f49c98495287e041c0988bcf1ae6108a377c0450dde2d12738c531276a1822736c0c523360e9c21d4dcd8d1e385a654c5e12146507264ec65d1b9931de64e8c770af232a2734c6790d61397e62f8ca508da3282722c23706311dce19f83510ee61b3a71fc5c3228138e627e8ff296ef0fbc5bb4e378cf24a9a717c6e7221d385e74493249b9b00d401983412835277e0668146854f480c15387490e3e039a3cec673075a17bc1f584470f3a102a00ac01513bd068e00a81a29ae700547ab41e7802a079a25bc015096d1f5e00a87d69adb00548134d57802a38ba0e3c015038d351e00a927698a7005470b47b5802a1ed20b0c01502c130ee00a903894f7005453d43b5802a0ed252ec01514b930d600a8f3c984f00549b444dd802a1372612c0152171139600a84e49847005496c4c21802a4bca60fc0152791307600a8e36983300549bc4c17802a4c8a0f7c01503dd304600a92f0864300541904c09802a4bd2603c01525c5232600a88c897fb00547554bf9802a3d4a5fbc0151e292fd600a8e7097df005472f4bed802a484a5f5c0152365176e00a85da97cf00548554be5802a3f924eec01513b92f8e00a8fe697c300547f14bd5802a38fa5e9c0151eb11f5600a87d497a300547644bcf802a3baa5e6c0151d952f2600a8ec49787005473b4bc1802a39b2017c015005d01e600a8078977f05b49684bbd87920eba5ddc6591e312ee635c94028d83170c2e494910d812ed6a4894a2972300545c84ba9823603da5d1c67d28e12d7605a8b5c9733196485b4b978cbe52725c6c66f1db92e2e32d94789713196c9af4867808e219a456d2c91159029628d80a496ef1af481a42f987ca0be25b8c5e325bd2db632e944e96af02ec8d043918bae0e425a6c50d23211fd628887f49697196c7a44b498cce39a2073c11701cd2d1e065920a919b02fc46643fb87922dda053c3fb014d0f061ec83c08ab70d5c2ad4b45843249ea5a1c36122d92cfe2269420967b0a549384b3b8cce4eea59cc66720812cde333902e966b199c8a34b338cce455a163c667058d2cc628792ee964b18e431d863d0c6e0aca2e2c65b0b892c7e2eb9426963b35b46ab4b1786964d1258ac35325fd02362ec808c961b00dc9234b09802a0f9c11e8f5881cf03240734a51871e49a248dcd6b06ea36da48cc6f11c5a0a1471c914092270d94487c60304d1241e33792cc8c630bf417a80db261117362e785cd088218c4a0b490389d613bc463449b8c6e18f424d48f580be01740e748ef8006169c7af41e183a607823a5c0bb1cc90446097922f0e96042c0888491225923ae00a8e951e0d239e20383dd017e10ea471c0690ac222947d584331cfa465246fcfdd27ca10ea46cc01514a102ae05e80ab07de0972433c3cd10cd23560188b26912302c444848d3844249ea1d1c38b07920e8a468c237057e461c88c48cd883202aa45ec13701e6199c88c83df0d561a5c95f838f056522b609b83df09761a8c34b86ab24ea0acc88c844d257d228609d854109761a5c93a847b0565227633f86b2912f1a2c24a849b0212149a3e4c57d0f92102a449c0150c8a1ab4950823f2051223e054860506ba09aa052c0150c0a1a1c1dd858f28c202941078eeb1fca041424f488d8d221a748804887910e35bc1b98d64910f0dfca354883879e0e7a440c0b3016e314a437c12f202251ca435c19f2665219e01a90948ef3047407c40a7814e023a262c7791e661edc40184c510cb17043634437802a10da425c015018a397c7a986ae908f16bc87a4841802a012c47543c189120bc401583c09077196c2768ffb0fe520d601383f5237a101a414c6790dce3f6a1a2c2df0caa0abc7e643358cde4602034c5f32829019e32d9484807b0a0c034403b9d5e50a200ac03b1612005200cc671067e4fca00ac03d09ce0d14033865f0bc640ac7cf8019066a00542f4902b0ffe1f142f1803b049a09b43064335802a2234338835320bd00663fb8e190ffe1f142f1801500323c7c414890f1dfa512c19a4829802a3c7c2f4947b069a0d44793884b261e22a201ecf9f00ce178c1a2865f002a00ec01e882906861b0c12684070ffe09b41f983ef0f8a0cd42f4860c866b0d1432f88ef293a0cd2417c5e90c1520a61a2865f007a101c1f983ef10d65274432477186ae4c7a033c067123621ba033c91b00ce00542f491030bc21ffc3fb87c51c324c2c4438f1f0da61dc44814019802a1ffc3fb87c51c323c7c41480190bd220ba00cc01925ba3eb400a88e30cde1b441a683510ab622b2414c01511be3e7ca0e890e868b0d144148f9910ce197400a8f9f11a617a42f086c323021ffc3fb866d0f8a3864468882f8ee21b4a414cf9910ce0cec1a0915d112d208e0fd8fbc868b0d1401d803d20ea23321a2c88110460d144148896868b0d1443383431f7d20a600a8f9f11a6177c96f4823802a1fdc70c87c3110120762f485e123011dc61a68f268c1f010c7fc455ba11e0a4477e82130d124aa440343359f3e22f2035cb15080d01a62ad8f7280cf3e7c4834065888e456200bc5e10d8d0056034806b105e01ac00a801700ca))) (q (q (ReplayFast.packedGroup 6 0x47ea0c9c58703b23f6428d840907c63a2c30381810276030c0c98fdf21f601e4528d0010cfa40fc35785b514a23ec27ecc60721ee06022c3d10b21b2181c2c381971fb9161e86c813b07c6030c303910b0a361a947c68fd922d63d740f98586a217436430390f6a1ff4cac2c3844d093d43ee48188cb09da23a287bc3e321c3030c21d50d983b206020dbc1b1090a06da868c63727c507660ec80a90c0e0edc0ec4fb18b0e127a0ecc16d03b23ec428d840921a1221e2048887197943466d89041a1b2434281fc67d0c7a386c24f4fb183b2181ca5580c31ab236c47d891a306fe28bc6454fb1998a28bc6394d59834e1a3e4438fb088fb221c6ac90411b490ede05f94aa83b307640d2903f1f19090605f80a9295507660b690e10a36181c34d86a50d1e43ec87b83b708fa1bac35c8061029a053c0d1802f0caa07640eb8240a1f7438428d84b508520fbc6a38164a1ef0fbc0b250e1a1c214747c650e18c0e1a9434d83e3221243840dc810921e7098c1348e9d1d32512401692bea1c3181c1b486ea8f771eec3954ea7810a3a9a86cd1a306fe436c64550d1998a436c63950bf86e637c285cccdf21b632b275dceb91d7620ba85bc27704ea01e2855c15102ba1492628c0b1016a31420f9c1f321e942a6516830113b1428e1f384ba8aeb07b42ba4c4d8bc24a8ca51480fa65643bc4074c4b98963132673c11f0232339a83fc3d1079a37d229fd07f0a7e3fca67bc11f024a33da84dc7ed042941fe29e907ea12b04f425d5093816202d462b507f8c0e14fc33c83e3097604f483f8e57295618041f786b90bb941fe31d91a50d5d41d626b9310856b093415a829a8dbb19e436e4345868a1aba36ec6030db941ae33290f51d124464357504587e6411281ad0351b6516fe32d85bea0830dd46ce50398c7619443278be2989702e462550359b1615e46d446ef83a61bba817c0b3001140a63578e8905653f7e66e90db19553ea67d48fdea03f180c9704ff98cce0af43574fcb8caa1abc1578fca8b1f16b403c4421884209542c74f05856e19526dac6510c9e3fe2539c37106ea36d24cfc0cf28591b8e19f89a48a7f1b9c4cf853f0dc6180ca3a869b0d1e1aa480f817f14e63c14128939f059236e2539c6e3049d277609d92588dc71b9c81485d30c8614fc37185610ac629cc2ec86071cae444c1a589dd04b20594a55453fa48614fa7f4c1951e7114fe29f86a92226395c36c90290ba6181c8e98fe904d540a637390289b73180c35c93db2681366e6cd8b1d06ee36e2814ce570d72181c89594aaa04f35c4733501f9cae04ec886501b8806177215ac5d3056a09327aec3ef080d33961178f5c99c7339467148eb852623aa0b4d24d249605a2808c60304cd403e9da860c9ff717848b88d198cba528a676c0251ff5316601980370062316265ad26721f632d2671cd1919c6046c6765003804e4ce2800c3e300d53fee01481689ff303845e44fa38ac63e8a7f4c3e3083610ea020c0430081339608f8ce4996b159432a455582b200ba020c045008232d205dc0bb025a15526a7c03323d93466090811f022e34626a4cd491a9d3f9e5f98bf10ca93f9669b8fe3a3f6320a7f0c04d00f13f7e6ad8da106f636727eec6eb0cf24f0a65ecccb21b6320a626cc4d197a02bc6334011879a00427edc0b11ed93c5e33f8f169fb3351c8b5843a9f9b04640634ce5824a0464672486781d6219c38f4c4d816a02c46264fc185a64e2a7d8cd9d1ab60dd46d24fab89d61fe27d4c26d1fbe0df41bc8d64821f04bc175810e989702cc05b8c4a9f3f032407d4b55808e2d527ccc6651c9d081602180330dda1c9410284ba9f1b181c3754f89806e403a6b1ca6b069e289a15cc667057219526a4c21f045635226a7cd4f043a358a1d1d10b07453e166a383e720352d7e1c58b5e9eff11043c14bc185ae002211ec23d17811e662f583eb09d6102c3cc94289ef72f341cb802e94bb199452e4a7b8dca29ea7bcc6670ac21a248aa4f758272030c46c42b58cce0ad27b9c343218935ce0248d729ee301347ae82770b5601e2008c7030f1e00427b7c1271edd095e0ea8257009a2f342ee40d781ae4c227b3c46d0192439a7b2c13b0975241e142833d0cba241a7a6cf4d0706046409384749ebb076410a4f5b9a5e0b5c6cc49a1850a0a1c4d04f59836206d405485209eaf012c02682f29ea7464c0dd81b5017601e2217c04d046601e2215c42f085601e232fc65f0cc6276a7a4c65f0ad90f6e33e83db0d593cf633882da93e727cc14189b29e3b3f742ee46bf8b82189435f84be9e3319741a092c29773112c5dc4f178cce0c3c3574f15850a0cf41934d5787fa355a3fcc5350ff21b1a783d29723153bae03683188c6b0d4c338833f050e156e58a90cd0fee52921abc663050a18d2044c5ff06ae084c847855b1e3a0224135403b80765072774c5ed0ee539de1098e769dbb105c2904ecf871e0ea2765c07f028d3b2611d8ec5846e092275ec0af23f13ade01880b71d8d3aae05d922a969b04741e5846d095924661a089188423112c719850d04222d32738c5eb1ce13a9e06681489d0301340ea8c1096df157c33286548f07407c3bd46d18ef61b4436987b70f05002e14482c68013086c8888715013600240058b6e9cf704dc9304e7983363ce273bc5fd01520d8c1354bcf846a) (ReplayFast.packedGroup 6 0x2da460281e1178d106600386a50c0e442420486ab02b6442433e89dd0832127c3258414921f33bc6398d3517d6347a3c9c34b1d2116d600386a50b6a12d435580091efa100c3c984f50f2e4f742934797800e1a943558dc48f2735cc204815a840b011c3c9409d813a332a003c00902f6243c1028485000e35f23a7c709012d0e8608f812519e5016e02386f900b61d3c3cb83a08003011c62c80010df22d7c7b1809318f92d7e0238bbc800f00244878205090a36c40be8405091212d40038caf1a2a380c6fd811f008e0f245af82171ae628bc6704b5f8172399a3c9c11f04de0ada003c4051f3205f40ba800687430e2c88383b0800f31642448007023e33dc6748b6918b6342c6868ba323f60e2c161870919e21e141d040078452122483f80b9096a12cc2348007008e4414376870906fe0ddc008809718f62cbc6458c97174649245e14007a0fe34fc6508df523f60adc3848045000e0bbc3c28d931ae60e841168d86840b00240ba8009121e05f423482051a3e181c5af8c671a6633ac3f287270e563d8c3c991f9015a312ca558405081210646a983fb1aa92d7e69a8c73016e31cc5f58cee840b243c303800908d2081405680b50172312ca558c5f18c2102420c8405019a31fc5af8c7c840b00240be820498331cec39e87251ec6439407c4205896a12cc2348c4118be320c63181190c0e03348ee872b0e2e09bc62d8caf040a0b441e68c5718323282620c4b5096611a46208cbd180e34da65ec469180e0464303826f1a8a33a41028a2f079a32e460c8d3e9883345c67391fb0e0a1c4438480310c0e34c46908229220a34ac1e38cb7183310641db4c078232033474580f897d71f947b591f8976b03348ee4b4387324e0259fd41309c9243e0048f8d0d72243c300901a921f3e3430383b7167e243a0c9c47f09120e5c0c94b3f8012100c7c686b913e71b5c2ee49dd88360eda4d0c3b7259d235661382f6917b17a45da46318ca618c2443d2c911791ed628887b483b313cc0ec484b8a8227723ebc12d1fd11f462748f7e8f9326844f946a38bc25172349c33f25f5120e08b8f9e88fb2cc43eb41f38b6a07ca1fbc51716850d161fb8b3e86630f8c425432f8696301a172c5ef0f910ade05a88d4856b197484c41f98cce30620ecc6bb263900a6046898109da25b2004c0290d461aac354867d0c0e002435d844b1c6a0edc8848fb11f960d143dd936c80133ec401484b303b2002415e914903f100260ec80290d5212cc0048c3f21f607e62148bea8013076400484b5229600a435586a909660ad40fc8cab1af634446d78e0d016a047c1148d2d14a2081420c83cd1bfd0ad635184b517460b8ca3941f983f2002425a914b030212cc0ec8429005243ec5ea8e8d0fa201e20fcc0290d5212d40ec84b3083629442148f0483b3181c1db80290d520024528833b011a257c4c0896d0bc2019a046c4ef09d625aa014c08d02e200a40abc44b122100a633e81570c0e00a431d92c90d5e530c800402982ae181c0ec8fed22123fcc33e808d0d72055c23d82b71ff241ac014932483b302340bb81571b8a0024046817702ae149c204841b02b7410465e4157811a181c34d8fb10dd61ae41a58dcc81a7029c6da408d801212d48a5818103b23ec40468e3501a618e43328157065e10544434157a0064cac7ae40d383b202342148e35001212d48a581810cfa12cc357842f01a60cbc7fa40d38852181c0b490030b0e4cac069408d9f62076400484b5229612cc303843b011a055c3338665281e48cc12641578cfa1abc0c0815b02ae01740fc944b298107e6a07936d2276112c35d92d3074a314c15a408d8c0e442400484b5229606040ec808d0cce19940fc832f096a452c33e8edf0a4e11f20fccced03f1023600484b52296060433e8349011a002425a914b0302076420390030cfa1abc877824c832712d40c941d99f62181c37586b9001212d48a581810d3619f40ec83310906419a0ecc6070dd6002425a914b0d3619f46dc8180836f17845c44193809651cc23f8c5281ab17642e986932071034e7ae9108801307640c982bd264a035474d86970c0e00241db851b0832127a004c1d903260af499280d501a6008c01591491d361a8c34b86a902ee05c409e8607036e06cc625851b22123f9c18c8fb1059e314c1728bb117062f7c5a78119001109060e18c410e7907660ec8607048107660ec81930d5212cc09e860721ee030c8c484091fbe3c1687d91af00f11f4635586971eba07cc87f41d983260f8c35186ab03b21f440dc8109235e43ca3e8c193027a0d8c3e8824c83b3181c28d8181029a053c1f1843b170e44240d38193083a1aa42348f0516d22cbc5d88b83169e03240ec4f0588f61a8c35586970d52120c7e587bb85c2098a349c48908450ade34f82b683b31eec8ee41938326181c349824103b11a4e1a58e9a83b307640c9867d1f6205dc78286070366146c23d91091fb21a7c7be82b78d260adc70b4fd99ff21abc9928665005300a40fcc1f904993c160c9860703b219f434d817704821bac35c93c70096033c74d847f17c23c127d8d2c91e35294666e8a2f1955161e33285b50d5d064e2c381d90c0e0f8c7ec851b0326464c0c0813b018601e47d8819114a13ec60ec8fd903260fbc28d81bb091205920c9c1d90326065c0c04e8b9ed6)) (q (ReplayFast.packedGroup 6 0x41da35fc6c70d7e1b12572c65d138127ce275890e8c9712846d68e0b0d52192a06ac34901a9231e336900b1e3d1ec62fc8773814209a206ac1bb01aa46243d88773149a0d442138a830be21b4c404834b123227023b9c33b0ee6109c46384eb1501231e2758a4b06a23bec404891911830d2c4df47738ee6230431a8865118e2a041da8a0690cb18ac1a886d12942202425f86f110c923062138a3a8ee717c44878a4b06a21dcc77d86210c5a41bc40447b195862aec25084eb06960cec4e3865d1fd61b1206ad189037612d419d80d50f622304105c4271526290432d84ed20ee0d4400c87f713f63864772820b1535230625a833b0942109c0038a3f0cb643141a880190fee27e470c8ee5152a082e034820b0872351a003c33b000d1ec606a81bb002a17c425a84b3067623044748a630cb6006450f89f316321ec45724b1986a21bfc7d690bc93e7006450f87730cda3eb457348c1867622fe276890e8f6307cc3d846c18cb643141a886c08f6310e403c401589de128419d80148a730d4470c8efa81ab06ec3d88b5f0f6206ec25a84b300021284277833b084e2a6422080d50cb643145a18f6081ab0cec2138439117e23044618aa300f2196c862821701aa20041ce86f30a7207040df8e670df62c64640840327c91ec60dd833b09421ec45388aeb0cb6110427690770ffa1e8c3b2846307323d842fc834b13b2093414281dd0f260aa4132836321511ec627781bb096a12cc25089f303e610e43d888f900f127ce0dd89f309421844596833b0cb643143fe87650696274c12681dd0f264324132836316b12d7e2138a9e93e727cc0dd84b5084e230c21c8e3b1f2127ce0dd84b513e63e44480841893e727cc0dd4b59944e277451949f3896a27cc7af4b2d89d21ec24f9c5af13e52c6e18a807893e7106448688f913bb178c5c449a1a9524ef248bce3b0c3d243e76a8ed70d89241628892ab184923fe2d28f988973042425c477b815242e2325cdbf06fe0dcc32541bb869206ea325c5330de61dea0ddc001067606ec8c4913902822664a028954837700040dd897308af115c4c2899912aa26341a8864a8377000419d84a10d3e0fbc0dd8acf1582001c55c41bb8002115c19d80010d3e06ec5348af511e218d41da8a2483770cec000869f0a3611044828797069a5184054848903751e5e3cb864b11fe18d41da8a2a920b196c19d8aff14fa43143fe891d014a0ed489987d9a71e28e234fc42f159e2b045428a5315720fac31584eb294212fa217c42f08af13b42778ae8885f115c34f842f06a229a2217c351088229bc2178a448d3f115c32d869f14d22ba454b90c50be21b063608e9e8d3f1a7c3cbc64b14dd115e22b8af48d3f110422b864b153a52847c9464b9e9616d640486d089730d8c8a1445788822bfc554842fa2f2431220cc4391c7500567f590c4800f13ac00380150f7a18943108e4081ab13bc22084630f421e8c77f87fd277a2eec551401589d64094003c4eb0a61000600080c507c6001c3038057073201ac00080070c0e0f8c321864f20a6005428c932124be19240ba817d04b2035200ac001000e091c7c6861b00ae0e64605861b0abe158431d80150612013c22b8904817b33746968d41218235ea045c0bd011609721dbc06713010e862f087d880b7112c1f994008013096c2ee40078012181c00083e320a6016c92f833b12a600a413684a1000d0c2633e84b506610026303800107c6414c02d80090a3602a40ddd3f90375016e303800107c6414c204805b04b244ac102cb2f03c3436c5a7405b8c0e00041f1905307de016c37541658bc24a8c00b400983c24534303800107c6414c1f784850012497c375804b091203140b2941883c3181c00083e320a60fbc242848928c105965fc8bb118723012004c489090a181c00083e320a60fbc004405b8d7227cc7f6400984b20592003c5e10d8e1ffc40087c50de6183429885e9131d000600481750012078430386eb000e190c327865102fa000407084190a324c8420a400180120784303800702fa05ec25984b50d524b243528057006e11a4184842f076e35cc204821700022e6c5888bad16a235c45d28b9d016e048402d400180ae12e41e8891700020dfc5ac8bfb040a2c6a000c15f074200045f444b982be015c01b8b65185e047c5af442f800e181c00485d30c861214025817d0ac219242b280d517c2442459e90a08353012c08281a917c100561f186430c7612d400a86ae88330f8c21d89a1170d0786004800702f607840ba846917262cb45d78c071701078600381e1001205ec02b8037259211a4184817d17e231245d78b67186202e4583907f023e016a0f0c00902ea078220ac6430c9e192424f817d16fe40e20f0c6070012001c8d283e7298610bc2af85d309721aac0be8c0317ba2f145c981e116cd001e004817b000e12143cb419387160f241d84007801205d4003415b8e220f1a003c0070d5600240be8ce303261a942c884e70c0e128423487970a360edc625815b121e10540e185e11ce1105639d873d0e4a3d8c20a9263183232da20acc5b0fca317a0c9c1930b6a001c00484f5080612d46b986a50d563df430383e70b76056c2048dc50a4e17ec2ee419380121014303800702fa05d4201869f0d561a9411c8233221210643258193082a023a325cbdf172a) (q (ReplayFast.packedGroup 6 0x528a217c9dd25a21bac21789791bba06249828d2708da378c6eb84170a51277605e945325a202f4375846126c614a2230c4611c15269e0f68846922f0c5c58d48fb862e0c542b148658c7a191435647bd9c761ab22b1c439086601e225bc153030912260a984e0817b02f424492d10dd635ec3758de11c1614941b893fa8913122405e92d10dd61af47818185215605440ac80ab1afa381c6569093024e0902244c0bd09122ddc2908412891302f4244846121560612244c3430dd613bc27580bd137e3c0c3098c1e88c335f42978e0688af19fc79844139ad214bc6ed40bd88ae118405e8c0d1bc21bac6ef852108260efa05ec46109120d0c05e86eb096e295c53589a90cde519c53286590bc6417c1b8836d06a6358418789e8896f118424480bd0dd60d0c25b8a611366111ca338a770cb2178c213917b148d12de1a184b7134e519c52d902b0fee386478f87c321763eb44f344b786863894a3e8659096e519c52744b7a8fa269205ecd7b1c0a0dc46f88e0b1dba14942908dff034e06b40d784091a5a11b405e448988c20cfc6f08dd91ace1bac6ef861d0a4a148476e841b1b3e10246e98cd106ee37240d381ad1a724874691446189d613bc52584ef09d62aec19f87bc88af115c52c84b714e1115e244845708c2359c6f086eb0ac62b7457584471586196c72c8a2d1df22cec20c456386a218d4432446188c2158c408c4b714b1158e244856315a218ac559865b1cb2287c77c907116761064375456389da2ab4276862b06a219bc786880b101220443d286f10dea3d347df85630dd6237ea338abc8ac70d448388d6b1b96158c1b5445788ae12246f092d10dd521966e48ddf1c5614940d681af1a4648c466844578912115c402ca6309da293222bc4570d3e1ef61a88e2b0282061222bc45713991a7e2768ac28ac7378c1a88dcb1c5606bc274c89119a512de531947d1499122619f8a5914e2298ca3e833f1499115e568890715d510be19f894e882b2c746cd8d60877f18442ee430986c60bca0ddc0bf11bd06a6537835115fd068e6968d7b1a82301c65541219c02383c2bc8d988207015c1e883c9185d005634593ec800f001c0d184b3002a47342af833b0242232c47d85e3084e22ec033810311d1048600a812109661052090c015037605d40bd817d034612cc00a80570ac2158c25a83090d521b9421c842700f20efc10b81a90a4e2ca45b18c2d171e2ffc5d58121008e0f2415b41a9896600548e6817502f605f432786510c9218ec33e81a91b6a028c5f141a98aca12140d494330911001e2598015239a001c081c4f51e35001e1a481a3002a10bc22b86e5000e040a22bc4571fda10bc00a855f061220f4415883313ba212222bc42f03460054327867d0612109c2939320885f068c21786e50fb510be2598015239a3c6c00a81030ac20cec25084e70a621efc3de8e2d1c323c7ca4988a8882b473478d4309834600542e9863b096a10e4184891683470d2400a81a309ea0b2a0ddc4f5096d068e00a855f0ac200040d18ac115f62bdc537865b0bc64edca4c81028347068c000833b12e606ec22b41a3896600548e685d30c9e19f4000833b085e147499094751e36068c0d48414885f1bac34f851b1889016e2878f12802b005413c842f00b600044c6442f885e13a400a45c58ce20d4c14185c48f2f52247a585c710121b4a217c3490f2e10bc02d8015096a12cc422827c8f2f1e5c28e8481085e01a402d88051202218c87d8b428f2f0054217805b1e262c6443285f70f2e24044318b4391fa19b47744b19896a12cc87d827c90cb016c2178f130676201448088e9121e22ea402c42f002a1e5e25a84b304f910be02d8001131a000402d8ac115d229bc19d84ed276e2bfc21783510f2d1dee1ba8df08ee337fc89f8d968913012c23f8489020a3dea13fc35d1209016e1a4827f00b6005425a84b30ee22cc485b47718ee2016c000833b037625ca3b8d3a100b7016c13fc2790029001e19d8007100909f613e827f00f1016e00080150dd6016c25a84b310aa42da360c4eb10c9016e00a805b09d312cc28892ab096a42da02dc00106761a7c28d833b00021a7c204877a802b016c27486e50bea1f6c00a84b50c3e211420c44e9802a00049db805a81ab1b947dc401580b612d400080d5002a25cc2fa86e50c3e20cc20c420b86ca450a0ddd0c50fee3bfc4aa81bb12864cfc28c8965277a26120ddd0c50fee1ff44c282871dfe196c22093bd209e25944ca8fed0d4a41ea06ad3a100b7082c89d820b12a6035402d8975129225641a88efb101224641a5892480b7082c89d84e903760054105844b0d76035433e833b00b61204034894f13160d44315865b0aba1bfc463898905022dba274c01501aa263a105c0d503762c64105896b12da0cec4f9842712b1082e0dd80d504162c642748981067643143fb8e191e3e1f0c4c18771127513a60dd80d504162c6419d84e90d82192e213895e89d327cc21384e90a4e192c811867120b224d258ccb1912e9082e06a833b1686082c4b6880592d600a4432894884172d0c0dd80d5000e260425a833b04161b06014890e800f0cec00386c112ba253486285f706a21fdc40289828d8317c401486c11299001e2508006968703544ba80d503762c6658c842712cd2c6619d898f09de261c9de87b71002) (ReplayFast.packedGroup 6 0x3c0bd8d0b00d60144027804900c6174c2ec88f5049e1874829829f0a3e108a035c05707323c6c321863b0d5a003c0bd809e80a30b2c028800f02f2034c3288e7f241d014600780c301a604e402883e300f21f547624051801e153c02b86a102de05e4035805116f230cc5b18c2d171e048c22e80cb22410146321864900a1034e0078057073217647d0406b8c8617642b28fd1179236d42ed87e7032a2e4a028c199032a40e201cc17b001f015c01b803900a2057c11c86a500d6018c025803f009a013c02e805f001e2dcc2cf81030c3a1544a558e6708120ebc591406b81a600e417c823900a2015c1cc83e3018a187403540d38592057c069817306fa2cd40b18be08b3f167c115821f1795167e600821d17b5058e02880d302be09640b1437d80a247dc1be42c982be0144164837d81a609420b1c16317422e741b68b9e85f300e42a8823980a2190c31d815f0c361aba0afc15f01a646c20afc0d3031201440af829d00721aa411d80c507c621042a4909508d22d9ca2b8b8082bf014401c813d200a47dc06986a90d56457402b83990abe304c60589ac80a300e402880d30d522782028c0d300a22eba069c2cb02fa034a003c4b1000d034e01c86430c76057c2a483e3000e08e430d86af0c3a414c0ba8899097604c406942398072152400382390d4a093488980570732190c32786490abe18ec1a58cb4847346a40afc0390a920f8c0039094813f186c127403980721e2417c861b0472093201cc2cb16820b2c04f8057174e0f3c67d8b51007205d4128920f23ce486c18b8ba517da3d9c5b5409f813e1a9c01c8d0b0ca215842b2817502be0a7c128920f23ce4efc90d8317233e2fb443a837d16fa303c85d8bd918590df62e992b720e5057e01c8175049d027e321863b0d5a186c01c817500a301445f84039807205fa028c37d182500e667e8d0b00ae0e642af85610072186c123875d1fae3e5c14f834b013e014467d89090b3e2b1204fc23b009e027c5bc87d324bd01460af8057006e0e644858c2b0df2399c38d8edb161643b4587403999fa015c02886a7164200e45d38b8519f62eb458883cf23f22c1c5ba40398072015c5b18c33171e348c59440398d4e15842b28d17053a0c3c15d919f1f2e00e402b8037121630ac37c8f63012e015c1cc8b131db62c2c591886716552c860af8b9b016e2c42028ccfd1a16190c327855f0ac218ec3568f5516ce2fc411f8d05200e40c459084271082003c43a8b791856242c321863b0d5a08fc2b08565188a148484d8bb31a2e0a740288d4e9a4b148c1b085209a4711745ad4d1f835a42ba68bd1ad0499342e02b83990c86176431d8d0b1a2e1ac2685c057073217646858d178a9a101a68ac2bd2291343e0d988369a17190c2af85610c761ab47aa8435200d30ae615805696072c0c4cf4d058696474267fc4591f051d763218649009a09543ae903899fb480490647d38c8619243e98259207133ee02b83991c2933de11c94b699e708e41634bb38442086c5d94b7396e62e7408d8b6a96e704640928b7299e306b49824cef8d16270c2458e828a531a1474141578a4e055c2944ced818639ba675c63f1c9e0b0a615c3c9079e30aa449d3d925d10006000853e87b719f424b8cd10932013c1ed889299d3087c5aa4bc181662f02673c1ad0d1d338e1e583cf1be91e461c583c90f220ec25f3c497009e2f9a668c6370c7a126265eccbd0499121e2438fa4997b09a474c82629917163c9944c81845210c263fc4b5096601e22c7c5ab0b1d31f650483531585319e1188e9c98c7376c2368d2498c30f748704c5f80de3baa370c51f1fba1b823bac663087e1dd2580c6731601316e807853498b3164c57745cb888e172a2d9c84715dd0e9e33285b3074d312e8478a1a98930c7c55d4a378ce619dc51b403d8cee00f2620c5ef18730eb43cf87cb081e4ddc2c04c358bfe1622618c31f150d231e2ae88c6898f0fac26345ad8cce30c206dc0db262d082610485ad265130c648b86b0985f04bc8974bab86a627a223cce1308f2422a263d4a1098e2eaa262c62b06a21314319ce291d4218ca612c2ff010530363788bba87870f5c1e14c0383ba43d25ffc26d26852fee0fb93268ee717fc3b94beb8cb6196452746338c664d9a5f4c5fd26512f8e32386b083cf079c1ae92990b4230d223cc0f508f12f761ff83fd0b4200ba172c3ad05c92f1e14390cf1e792f1632e904a95cb196c5724bbd8cee0a1c3f54bab86a246e43694ba39236372a5c9c5d3013e108a5c3c63d0c8a1aba46acf5711a92dfe84980af19892dde00b907712e52dbe8bf84e281bf037c83a4b65846e0bca5afc07500da10ea466c33f068624820a5c7310295021603f808518ad1a860618e64804f233401392728d2b1a8434a865496b31a4434e812f1f752d0e9cc8da106e23692169c2d317512c761908e7e963733fc67e845908b633ea314c65d050a18a258ccd051bcd117e22f8d0e95f732fc0578c688c833814696846d1bfd0bde320864d05ed2bde22383eb23051a661ee84068d1b1a64346865494b719ec1c845d18cba196c4e3408384260bca040c083010217424e1c66722a912de32d86590cba270a1cbc3dd07ae0e5a0f4c1e9058d10be16391510ca6355c27140bd859602f2209c4131bbd02f605e8c3b017a12dc21749dd8cb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa640aa903c86670d24865855511923c0c35e92d110c20024199863f1cd915561a488c91d6609447818235086e13dc0e59449030a0e942aa46ef800e29b2344c45b095119a600181d51d3a162218ec31d13bd195606682d701ed15c616b8b53013514a666482d5196d12e61ee940e88ab12c429f439189ee156210ac2790d7219e437292a70bea2b14808938504290e3e20187d2858f3f3c58541f58d4a44642b941ef80963f4a06dc96d01b651b452640db81b628240fa8ac303de2b04985880d0f8a17a434489c10ae22dc459f8abc83eb25b40f78ac10d12270419f8a831ca612e455e40db81b616440f78ac103ea2af42c98aac83eb036c2c8868910d2270206dc96d0d12270414481ef1582199c33f830f03ea1ae43778367119e14a47588655067e4f3c55980db08aa0e441c7801709ce101a0fac1f50d120d2c4e041f595861a244e0830f26ae1a244e08289058e07740f78ac106a215c44178ebb0fc218843c6856d1ffa2af20f7c1ef15861b940fa896c8b6f3c5c84290710b6e44f20fac1ef1c6e2b0a0f7c33f06a207d434489c1069607ba0fac5a70b5e2afc37f8abc83df1a244e081ef03ea28241f18ef883eb1a244e08b710cd22af20f7c82312da1a244e088cb170a07bc50481c716e22af40fa884690470d4419f868913820bfc18788df14122afc3388823178d07be4b6868913822cd45c281ef14112e1659d8ef9002a12ea0f7c96d0d122704465863516e2139c55e942f03dd237e365868913820c3c63e86ff11bd2ab617d8abe8d132ab4561868915820cf48818b8512d91a2614e8ae50c0e0cf4142857122821ff43fb88030eca395437a8b8f14120d3c1808acb20924324155868907012e3e19e829d15ca2e3c2b887ed15860d447d392c4971f0a742b88aad15862e3c19e835115ca3c647d392c6971f2ab43754b858bd20d442b887ff0fee1f1470c8b151dca28241958abe955b25b42b8914115074f3c33c8ab3278a0e42344c221017209cc87e90ec82af4b2c27a81568bdf19f44854391872219645728e5315790e463fb8a8313ba2b0c4b693a1155a0da430186b90ffe0fac1c885c9287a30e45048abf0bba0fc496e43918bde2a0c19f85710d861ffc3fb930d1caa2afc79285ff12da2824344821313ba2b0c35c93a1072217724eece551c321a7e19f94928bdf0cfc2b885ef0fee3954792896d1412233c56183511f4e39dc55f45ef8ae21b0a25cc6592945103e19f89dc8473147428284b913b2144428d8aeb0d3e0cf45c28a2d153e2bac11c8aff0bc2019c5614239867a2a7c57583eb12020d8c7d6823928863d4457e820d040e026405185ef18fe2f9444b83ab1d26103c7b0879b181a2be225cc5050a3a144428d8b85097228b25c2caeb153e2b0c5c0c33f1f66019c3dc85c31e663c925beca2f19291fc625881c90fe12d862258d571d85044e313832681b3044c06c8b6096f713ac3d943f982a60fe25bcc28920e23c5c79090a296eb07ac3d844bf89d60cfc7f784be96830a345a0440188021772488c4e7122200a25b9c11d01921f9422d90e896df4e2c6894b6ba60a05fa599c34f16652d9e33c86da958f196c32c8ac685eb18fc17a4b638cfe199c58591428dc70d0c3714b61a0aa45cc73f4b5d86a22eaa5acc35312752d060f582c68fe314143f886530d1604241b1943316812d4698589e896832f9410682fc93630cfc1a189b0967f0d2c8a9455582aa155259bc65d12491ec633e8be50f610d5e1a8833d06ad2cce19f8ecc9657318c6ea4b298cfa199c35882af12152c8e2c88ffa96432d743d3400f801e33ba243c00f090d2c4e0078c2e8d2b003c34a4b11801e2d6215cc00f05711a36007868c877f003c1df49c3801e270a587c00f232d002600780089617003c7dd4b07801e40a2475c00f11d52b160078f1c946f003c5dc4257801e095a4f0c00f1c2d21be007886e8223003c08840ab801e02aa446c00f111906ee00781ba9143003c450488b801e222a4d6c00f18a5242e007936c9213003c77048f5801e4a6243ac00f27d521ce00793de90cf003c9ed4861801e44aa42fc00f26c51f9e0078e728fa7003c9f247b1801e2cda3c4c00f249d0976007825c8ee7003c88042c1801e0b0216fc00f05bd0ace00782b28ebb003c93a448d801e1232377c00f16651b060078bd08d4b003c7444655801e3a52328c00f1ae9177600785dc8c9f003c32a46498cfa16b2321c099081918ee2f687448c633abca3d43b187160ec2314ce190c3718d4a4545db9306022449d45d98fda27e22e9c5e92922005a045c00f0115167e1a8894c8acb0c7c5584561a61624d22afc65b27dd153e31f8be28a9719bc4bd44c5863e25d2211c3410c51108619f84c4875f2dbc784437d8ca62cfa069c2e101a50be635d92d2859709dc3b942c9867e501211cc2790f6108be19f86c0802b042400a406b80ea01aa104c6450c61058e3378a3682bf154c8a641038bfe0822069c22f1ee1027e2fe842080d701dc7c24057806a1bba028cc19038500e606283e317f1003e02b83990bb2101c0358051009e0134025800f0ca2157c2b0817900721aa4352921902f639fc7e28bb710e621dc4308b7b10be2d8201cc0510c86174c31d80390d5e186c7bb40398072003c03580510a96013403186430ba6193c12790c31eca47d4990406b8596) (ReplayFast.packedGroup 6 0x1014a3740b19b6206f4039805103010276006817502e236bc67a852f022901ce0398f63013a356c7f280b103a101ce039809d0162332c34781af1b6101ce04e8d5b190602d4393873d021a348408c80b1199601cc0e18db1034a06bc69b8da51686067403f82cf069e1f344ef81ff0e6904360588ccb035636c2058c0b11a6e04340588d3702aa34840d08db082ab08040588d37013a356c04c80f503721a3c09e8154840302c469b809d1ab6080c6d881a702ea2d0a0ffc09d1ab633d408f800d0e3a1ca48769389176a0674251829d060211a41678dab1b3a04f43e784ba816302746ad82d10e263d8c05891f91905071e09a8e44833b046485a409d9b6206640cd8263009a01cc0e3809d015a34841f18dab08da0f5c6d4409d815a34846d8818f1a6e033404e8dab0ef21cac38b819919960f1c641409d9b62066c0cc807302760f8c061809c82533af4665409d9fc2098a039c073015a0272039c2f100e634dc086c1a71b6101ce0ce807300ee003409481ff1ab602b4690810d02f2080473e8e7b080d08062408db083ff04a403982ff001a06f40ff410d801a33d48898469000e0434a2b412980e60bfc0948d21015a08fa094c0731b5608046ad82b700e608046ad80cd008604a410b872705a62ea46d88da505aa06bc6c58ccb046608b40588db31afe0f4c01a86f884030334100872705a60f02100cf631906498c10043c19b4a066c6d842f180e60bfc347419d833a02b403982ff047f339c6d8419d9b5202746ad819d1a6e348411f8bb50e4e0ade7b18fe2847f3484006846908da444c6d5419d80e60bfc6ac8db0813b02742088d36813b06746658d2100e603346d8819b1b4a02741694201833a332a0ffd113000e3ea20cec1991b6101ce6ce83d51ab601bc03b80731786362c022823f1b66320c0ce81ff1b62069c69b820107a60f441e68dab1b4e36a424080aa8403085c15b41ff9ab6046469081ad1b6106766d283d51ab6320c05a82371afe00d4037807700e62f0c6c581d3008a08fc6d98217001a2fcc0ce8d2102320b5c0ff87030eae1bb439683d307a248246d58da7115a33d20cec21700de01dc0398bc3047e08dc6bf8d8b03a600d41ea8d5b190636942958ccb033a34dc1e08127023e36ac67a80cf1fc61c243a981ff04020b3c17890348783085c037807700e62f0c11f82371afe362c0e9803507aa356c6d2852b1996067469b80b51b660f0438491fa878301143a986fd220a07fc10083d31b520b3c2bb83c11b5514ae05a8d8b008a36cc03e809b0e2a1d4c0ff8201059e0b5c2bb90351a420f046d584ad824e51121eac3d50823062c200cccb145e320a1eac06f00ee01cc5e18d8b1a6e3b240bb8cf5190601fc6d880ad1a4206640cd8ccb1b4a02bc2b841bb883606ea12dc0ad1a420334064825b1a6d0cce33e86b11c361fba086c2a31b4102ee0038f64815b003405d8ccb021a04b400681cf015a320c03e8a18821b06546d8400d821a13dc00642e380ee085c1de83891f11096e0b58cf4813b027439342419996320c8789262821b15146d8400d9ab636c429e800d1b5502767b19263190500366418daf0a5e049c00682411a6d00366d781270a5e02d40e1873d001a369c38d873b0e4a42c403f8cf5013a34840668f6d247a11a46d480ab882e406204ecbf31606033c095809d0916124412d409d8256033c09381c30e761c4408681ab0136332a028cdaf1906049c29780b503861cf40068da700a2348482a93050d16122c055400d879e11640064051824e320c05a81c30e7e1ea45a68da90e761c441ea838d00a211a480c922d08120272028c127190602d4028425b938603ca101c2031905090605a81c30e7a3d8c95b90891995080e6d581271b5e14bc05a81c30e7a3d8c93181d1999606946d84155834e0f8c29e84bb000e2d0a08ac45b01b502ae5f9905513863a6a04bc3cf0796369c6d4838d21d501565f98127024a046408f8dab1b3a348467a9055019e4c1417682e3164a11fc327405390d62d0a020c34917ee0ccc12d8909004a448c0a881550ca200440208f030d7a100c20081892186057c7a0861d00524fd46888dc11bc20a8c49240419e0605540798135264a01d4829919b0c3a1ad2008c333004a0d24891815102aa096c32889091e061af4055919904a207540f681d1005a08d45fb852d09ee1f849978e9b01e604d491a932500ea045421a80110b76296c2bb84690082014c05a824080a7014c6b08d5d197e2bec6af8cff00fa43543d3405380a601546608d1d1a9a498c16a821d27361c2202ac4ad00b201541e780971a96346c38482d52735014e3d687a70eae3d8c04b926300a632ec1018cb280830454296804118de31ac62e8c6d18ca31a467f875904950106020841106f631446478c93192231d401b8459079e08748464411990a32246278c8708b20f3c0588f6e802301d400883bd20a21042008c115008214b41af80110a8614ac3c680971ec61cf40e18d49204d1e3605a80af198514ae62a8c711932328c6538c79193e02c422c878d1619004629683910a5611a40088cab193632946578c7b194211642bc879080232dfc04b8705104636546fe80111c11208e5bf80970e121ea467184ac8fc30d241288f03046a072c21b478d843a087c6e1425b86920ccc781825b2331155612d8f0282ab)) (q (ReplayFast.packedGroup 6 0xcfc06d865b012e263c9f48019127a394c4c486ff13163eb42ff809d1319025e042894f012e1fb449e8287067e036c05d898b0cea16fc43389808177180c7298989012e0d2c042894f067e3efc04e87ff291e263204bc6030dca263404b898b17f6262404ec085129e036c20787ff0f8e17841a5809d0b224f5c7a4409d810a253c19f932905f624f41a7824f04a609546468a2f199d025e042894f01b61b944c6840f0ffe1f1c2f08e531312164c7a4834b27ad021604b8349010a03544c64097931e027404b898c813b0d2404e9123108a232447a409d82ba26044c780db09da0d240ae898102b2036c422947d12f202741a1892b16ea094204ec15d1302243c3254085812e263c06d8845010a196ca1487f71dfe4cb40a0815d20d2260204bc6cb012e24f4148809d015b0d34841409d8d96025c49e80db0cb6211404e88890112262a04ec085067622f204bc98f01b6196c4228353283e1dfc19d808589ce30ec0144073891a127200fc01f19a601cc04e8ccd00be018404282cf06960c62042c01f19a6012c65b8177196205ec66e8cdf00c6481c22d8cdb0a8202ea039c01f19a602746668cc5212601cc68a8cb080e7012c65b80c90066046403982cf240e4e2c07b829d01ae1caa039c033013a33340278cd9009a33240258cb700be018418c829d01ce515c38f846d19d2336c3558ce0803f01cc662801f02d632e40428c57013a33340268cc9012e0a7415f870d198d025e8a4801f813a33340278cd9009a33240258cb700be007c65882a7198e025c05692b319c215e4722858d068621da056c02100c60ea4658804b196e013466482a7198e027466682b106760b3204bc073198a02b414e8096815b012c65b804d19920a9c66380ad1f89025e0278cd919ae0f240258cb7022e039c38c87230f1e1ebc04b8cdb08da11742554097809e33640258cb7022e03242a99121009e33641e4809d199a01346648097113233842348579076102b666b804b196e045c064809d199a013c66c8567021a0e8c0744073809e33640258cb7023201cc0568cc71f8a159c62b9093229232c407d8cd707161c3c0278cd919ae0f240258cb7013a333488d810d812e3e6207dc04f19b2013466482ef0ade338410f83cd1ccd02b60268cc900e6012c65b82a7025101ce849829d009632dc07d8cb101ce1c7c38d8033023206f40278cd9009a33241778ce919c2043466381150df20134664809d199a013c66c8c57015a01ca08ac04f19b200841e48154821b0a740258cb701f632c4073871f0e9201348538cc881f70a7404e8ccd009a332415f8cc72126315c85387470e9d035e0258cb7022e0274666804f19b20134664801f19d2338406b86ab0432336c663845d03a5035e0268cc9009e33640258cb7022e33a4670809d199a0bbc76383cb00e50276026804b196e14a408a81af013a035c658409d98ae00c408a804f19b2008407d8cc516fe02741e683c919c2335c8779269198e159c086409d822a01340258cc9196e046c04e80cd06f632e40b88cd281f70454026804b0a5232dc08d805f02ee05ac6698cb9010a033466f80fb0e4e1ccc1bc831d001a33542a28e78835f0a7400f81af198e0454026804b0a52332410e8cb70236013c66c82ef18ae00c40e88cb109060a8c3958cd3048e003405b8eb716aa0f2467081d3a566335a0e8c29d229106be08a804b196e0a941508cb119a605dc0b88cc518ae301c65c4155a1de335a094d149196104560278cd9009632dc2368cdb00c6017c234875119bd04360268cc903a6012c65b8529021a32c48a4829d03ca1d0c381824a821b0a9406bd09d090502b61f28217079602b410d8ccd001a03144208cb708da035c22e845b19ae101466e40d787ca03144208cb701922d3c7c3852d016321848cd40ad8796331408f8b7f05de0874733409d843a0b54307409788ba01ce3558cda80ab01147ff405190e205fa006c0511ab602b469080551b56047412d809719ea36c404e846d1b5202c46d7845b001a34dc7558240801b01446ad80ad1a4201546d5811d04b6025c67a80b11b5e116c07487190e6202742368da908d236c4039800d082e148c25e81491d4e01eca068cca816301446ad80ad1a4201546d5809d08da36a46d8841700a2356c641816f1a6e01fc0568d2100aa36ac04e846d1b5211a46d8809719ea096c08e8073001a148c80c84bd28de052494280e8813b025c67a80511ab601546d580ad1a4200343f28b730e4e36bc0b78f630e361ccc0bd8d371b42320c03f8b47063a36746d28b570251025e00680511ab601cc099914a80a301446d5805587c636c45f9800d00e606ec2004053826e4c1482a80cf1d363a1423f89c280a3014c0288055275d014e04b805100aa06f40c48db1099a014467a84a1013a014c690810d21c5014e02a8052813b01cc006846901ae148c690841708da36a2028cdb100e602740288d36813b01540de809d1f52015499a409d9906027402a8073037a3ea40588d21019a045418d8ecb0e6e1c2c8fd41159b4201cc466405182e60142058c0cf2505027602a8b42812f01540de8fa880ab320c05a809d1a6e01fc6d88073001a02c40be8cf50196045487687190e461c4439287310f5e052425e805508d2148c204841b2166332a02acdb100e6015425580f9012e348208ac4a1021b) (ReplayFast.packedGroup 6 0xd4437b803e80bf0204026853d0a76150c0a0801d00be01740308063013e05a435e839d106e140441584c30f6e420400dc04f0096126c1a683530036207a04fc081009a14ec2a18509034e0544282801d043600741a88df0809b01340a88153028200740b682a108420e843d9809f115e1f0c454821f10fd05b64748421114501360408141003a1b2c0268091107a08fc42687b31e3d02460a081f70039020602f805d009e012c040816f012237bc0c6815f039e125c2ab839d106d0246040816d003a02440a98151069a013c026835306a221fc44f92a91d5a086e44a8a43113502461a98351103e45744134081803a0204048834d06a60d4440f9331104d02460408141003a024441e81f782ba06be1648826812302040a0801d012202143e888328123013c0258091256a20da048c01d0cde111c5c68e510bd220ac21688548103050400e804f00964c640a98151069a0204431889f092e226c3378447171a39443c185e9112a228c21688ae81034c640a98141003a108431a8363110900fe00e804d212221b41a5833f0d2618d46c688ed03ca07dc6c0401d803a090400e804d009200fc30e861104cd00fe0d7821b120206bc48e85e70bc20b3401f890d05464dfa01fc5e10bce15740d78815009e013401f80491f32235c20284ef24ae31dc3ff880101021f14379860d0c1214c444085990b36129c04842cd835e24742f085910c120a8e3ef86f124ae235a10dc05d009e018c48a82cd00d2102421d41af803a1b9c372805d00c610ec0d786010db24c4a00ec01d04360b4c21a82a3221e2152151c2a306961fb4887806100be0c64a3282d1009a012480842d18a7e0cec340826d109a179c62686571cd10a8e21a910f1fe2215429f82a3067e209a151c04f0096375c6938ddd08da20da10dc01d0436017c02e806100c610d421288c305e20a8a10dc8d7003a017c02e806100c6494413188f909da13dc705401d80ba018c16886b9003a0b9421d85f504350b96300801d0d72086e20185dc803b0174031821b003a3fb421d87db01090076340821b11fa017403188dd063a10ec45d801d09423c4c3ce83a2803b013c10d88dd0d0223f418e88bb075a37fc3398e01003a164417283eb074723a428b8084803b013c6fe86b9003a036c33c86b510ca116c1598d0c863b086c455808484371a0418e83a3113223142778e05094e086c45588368437013c6ff8e05079601346cb88e10ee2204c024801f00ba00fc031843b2336181c00680b304361bea1d1c68100ba018c7f68b3108761f6c41e8903009e01344158833109a2e5c3b885af10910c76234831d08d222641ce8903279e20ca1cec04f00961902168c9010746235c168831d11c90b4646b83a312020e7447c84eb009a018403183b105a2243481587f71dfe4ef44618ee3084e16ea168c901073a23e427583a30762164446b865b009e37fc0258d2d009a365c024801f05a2381459686ab059a16bc6e0857b123a046c16a902f1d7d0b46480839d11f213ac1d183b100be01740308063094207bc2d782d108750ec6027804d25761dc448a43a3876e0f5443e8901123a10142f088d7226e1ffc1d187c520b60ec42c8945b12290f56480839d11f213ac32e83a3076224541db891d080a50a42f085e70ffe1f141e0c6090b223e621dbc3a3076e10147cc43b78b5e0e8a1d8c40511fd0e8e480839d11f213ac48685e320561ffc3fb87c51dfe235c9de88c3084e24749bf82cc873b017c02e806100c6494427a89012312239446b831d91323cda178c4ff24a10b4e1af86b90b42180c2ee41e583ca437c5a2409f85923c7c5bd889e80432e2c06d401b80360084390809e85a3146c92842418dce0902166c04f009a230c48a85fd20ad0a8e151891c856f20cc811883c854723e445888d685430b2444f42638092012c0e4945484b7013c02592b4849751f445a4241863e235a11fc5271dc6149210fc04f009a17cc96042199fd61b1a101c5eb0c1908060c29439031107fe34385fd272641ec1f38ee3046607fca1f8131040107fe83d83e71dc608cc34385fd272607fc100c42900f107fe23f8fc8820341ec771823303de04042154155905205520fed38b1de107a61f785dc83a7199c5fe864e83a300945fe891703d106be024804f22d505561b486e0825313ac2e541158a3e494a086c663274d03ee2fa87e681ab04e418c40bb919a4d4c19d80d50176035e28a93cc80131aec1f98009049d035619d84f507e6035430a824e81ab387c0a988cc8177503c1ee9053049d027e345876f135902761a78954812f001c5944085813a02144a7809712560a1419f80db0cb6027c49e834f0602389c3b5878115960e0405c80bb1316157433a8f9b210e07f408c81c30e821d7c13985e1202e2f1421f8f6c817702144a7833f012e24ac06d8285013a027c49e8301069e196c713878107022b2c05d898d0b4e1b947af40bb8172025c495893d060202144a78285067e036c32d8843107e1784207826f0ffe1ff43e3876521920aac0ee80e5264e49bc4c4839d0b3a15aa04fc6030cf20cfc1b2933f05d226342f0840f0ffe1ff43e280bb10ba262c109931f1e4e09ac2f5809f12bd02ee99f89790a0e4ffc1db409d810a253c04b892b050a0cfc06d865b131e4fa400c901d127a19b44c58fad117a263204bc085129e))) (q (q (ReplayFast.packedGroup 6 0x9545a28bde8a2b0964173800d06fe3012102c40904090cb69b2883a840b2184054820484c3010452a8567138e19842f1826112ea0d0413c92d1049a07743c98f1106c6284486484350eca036c3fe84eb0d9109860208975159e29544e383410bc6198488187ff0ffa200c3e387650dea13ec50882610ada16442c982fb159909864e38341159e440c3fe876510061bd427d8a110fee39543ff87c5050a12f40ee8251049a09b4196854905fe0a9413080db0dd613ac1018a8710c230fc0be8b6884c30d8c0e484f703023a6c28a82608a9309b456782ab070e038c0de8181298a1522196c141065a1724626454984da0d8c0c084f704062a1c151886125523d641758c04856b0c049a541e782a2079a009c01323fd039618380e5056914ee4b88089126d14ce225941300350f56217807507a914ae27586be8a5313b489a45158c6e4a2a283c6a50ee605fa272c2fb0d4e020a26ece7705462b4a185c22d16c90bb61448667260a2c2c1768e7e83e30c2c0f8800a89871a2c4e1449784f20d8c0548f4e88771a94079412d825a452a1d0c1530fe90bde1a384de85e70d94174426186c619fc17981b1230a0bdc13083a084d3125c19d84dd04d22aec21d84e5137d10ee1348abb0876292c1a8896b1e32246450388090a0d09a61348ab90dca130a134c49709ba036c19d860704d1137628a84dd1575147e301836525c1145621a8ab90bc2125c19d843b149617a428a87ff0fee1f1470c8b15140e0d447728ab7065625aa28ac4351572125c21d8a4b250e2302261c7ed042b3d7c2dc85a70429125e28a843b1496125c503851f15762dc478c8ab528ce26fa24bc4c30a3e2aec24b89bf0a2a10ec525833f06a209e48a78ab50dfe25ac7e18ab68a2b130c21d8a4b067e147c55d8529140e125c4df851512d514a655c85e10876292c19f851f157617a45b88f19162a2ad44df87dd22a5147e26184dd8c064b841b4896a898710ec525833f09862ae426e84c315721ffc3fb87c70a3e2aec37282a126022ad228fc51f101210ec525833f06a23b9458a8ab71f5a281a28fc43b14960cfc37884dd9f7e2ad415084dd1575130e06d84c30876292c303833f06a209a455d44c38876292c06d8607067e09a455d8ab909861fdc26e44c39c3251ea21dc34926fa25aa134cab909862a042f5860312d60da41348c4d0cb2197455a8e53137d09a6296826d049e093413482650f2602841d3843a898704544b5401183de004224bc96b261e292c483849d155504061dd85010986040424b45159cc6292c1a88e53156a3efc5b887f7140e3864283c6d30bda17c455b8e771501139626e87f712d651b45258b15140e0d8c1a586cb27a21bac7db44dd9f7e2ad472989bf0082197468c8a4b25861b1455c8285140e168c85e862b118d130e28081ff877607fa253c04f0bb91296352935a83a7049c846401b8036074a0e8c01b03a1004600d8010893b006c3f8404180360102246c01b16c1120e00d87b088ff006c58e4039803600e221bc01b0c9110be00d85ac885b006c7ba442b8036322a214c01b0b1d106600d8c7e8823006ca114401803623ea1eac01b0f790ede00d8916817b006c05e43b58036158a1d8c01b085d0e8e00d841884fb006c13e437d80360df21d0c01b11d50e7600d8a5c8663006c215432f80362c12190c01b1721029600d80a4863b006c58442f180360cc2172c01b11b10b4e00d885885a3006c6b642cd8036355a15bc01b0f69058600d81608547006c1da42a1803629ea131c01b184d096e00d84dc8497006c27242418036308a11fc01b1841087e00d8c1e8437006c60e41f9803607e20fbc01b086d07be00d8b16839f006c60841b380360c820d7c01b1811063600d832e82db006c956416980362fe204fc01b17e9024600d8bee8103006c5f2407980362f52031c01b17a5018600d87d480bf006c360404f80362f32017c01b005d013600d80788097173c25f4049894a06fc299403f8d72218200fc5f50bb900762ef937e8037017c026803f0036007400f81c9106d007e024804b1a1d007601f804d00be006c462801d0092012c2a2883709fe06c428488db069a22dc2f8902c8037013400e8061003e14f4282853b0a0213e4419883d10560faca4484ed187e006a00fc049009a018400f805f0a5a00fc027804b092e154c2a481b322d220cc41e84ed1a8235ec7ed8d2c80c315442a181ee80bf017c02685430092007c29e804f009628bc72f405f803a19bc01f80490096017c0d992cb056d017e02685530aae013c0258e0727fa380202ece3d0d99013602685f900ba018c302843a809b00743658f77053e012400f805d00c609e4517843b165e218201fc03f009a017c0ae90fa80bf017c02688a7007d017e00e814105910136026803f00c2017c276825b1189017e027804b256a050400e88db02ba017a030c42500c205440ae8141003a020412588b881030074723880d10121f1476886f10102463441e4081803a17c42e083eb086a23c4881860d10da09b41a3824e80c301840268263003a05040d74061803a05042128060809b050400e804d0a12054c0a8850500be0186164889f15ee2252026c04d007d017e164889a809b024441e84ed106500fe040804d007e13fc048403f8102013429d8141003a017c41e850902a2141445c889f11b6) (ReplayFast.packedGroup 6 0x476c4414063896601540b58d3b019e374401b80051a4e010c60a8c951bc61504450809b0ae236dc2bd91f90236360c38486fd00c6089c00640cf80aa033c07585411bc503ae60a8055019e0f7c09988ad060a378c23d80eb00564c9433382b9160e0c7412440eb87be4cac40786650b0e05b495f40cf9bc601542a28c951bba11a402a80b507ba00146938c15019a1de4393872b1ec61c5c06781bb004d033e02a8199078e334a05ac16b1a75026e1e783c91bba12046eb407d8156374202acde3000a349c6b5811900aa377403e8d3b013614b416b8f6d038611a4236873f1bae13dc3d48de1015633fc6e8409b9ad6378c02a807d1a7632546ee80051a4e305404d846908da375c95e841707ae19ec1de802b07260acc6db86b506fe466c6d0409b800a301c693407d80aa37746f18d6b00fa05cc6f0852f192a02d40028d27023202140e181a50e7a4abc669407d9ad614b46f180051a4e4adc6698fcd192901566f1853d026e378c60a83e309760c1423d80550eba0aca02ac13700aa0f8c18282010cce0bc47d44055826e106c6b580051a4e05cc69d8469176a1c9c3c38c9480a3106433e90d1093e278422681d10101011e16b8d6a806740647478e1b07c246745f44005800a378a013d26319a5001600281950a8a04b2002cd6b05ae001401380471bba14bc6f0819300a24dbc68f8d3b1b9600cc097812705de334c1bb8da1047603ac0628091108237446f283d7006e489438a8055095a363c11282eb0cd2360a028c49300a200145b540519ad6009c0238ddd0a5e3784296800503423bcc26687ed0a49011e028841d02fd009e0028d6b008e375c013936f1a76026c03e8cd31122047c68082e7133d026e6b58005004e4dbc69d8ddd024e13a4019c1ab16d5009e0238dd7000a00cc0d580268067011c6eb809b1bba0e346b5800505ae0bbc0198cf11745026e6b58db7024a011c6eb8005083a34ec274807d87b206ac916802b2471011e921804680a3001460a80cf19e2267c6e582cf1236043c74d88871b1e0a7415f8dd10d56360c6f2856903c9011e0028d6b1bba049c023812b260a48fc0d584e91a75011e6ee83cb1ad6011c00282d700664dbc0bf40339a02377402893e7006636dc11182568067377468080331ad6049c93740519ad600cc6db837f1b42049c74b8db7043a363c1298ba2800b35ac16b8469090a123c6ee8dd7024e0f2c0858d0100a236dc03e8c95013600140888de084af095c6c141119a0237741e58111073f10149f34111824e2c84254409b9bba35ac60a852f1bc23ea40458cd3080a498c6e893e70e121e141cf407d892601460858d01090a37742478dd7079635ac2348051034206b469d8dcb01960ddc6d080eb27ce439a028cc95182a0444028812f0216340401984851bba123c6eb83cb1ad6049c16b886b20124adc6e582eb19a6363c03e809b06ee1c546d0805501223792085c4910916305406782b30256033c2458c150926042c2618e9a892706b45d1438d871a43aa0c9c3cf080a3742018cdd10b0a010c6f28dd108da04741e684930b1e36841e68031032615e42cb8d8f211a09540578cd28b1f0f3401880b7045242322c6c373001903de6b58db7024a00cc37c871b0dda1c940988d270192039c6938d6b1b6e049418080f684af36dc60a821d044e08ac6c78da104ae37922bdc11b0086088c01a854102d634ec64a8b270ae330540578cd30adf06640dd42d7816a32520c5c1970316372c69d82d70caa1d54469456b88b2159e0bc8de0871b0f2c1e78dd7071a37421cfc38b07920e7a031c23500c5158e1f185531ec9095e877802b04ad0c1633e84ba81d708ec2b140058066116c3448f870f4e1eac002871b1d8e0c14075456387ba0314420441b87c643e2173c2e705d6431c74d408b8836022a007c30f001d157633c87728aaf0fac22384be84c309845644549860e06fc1c143b98bfe084c709862f04d60ee40518262898b3de417d8e130c5e39dc1c992da865b114c0174095812a10d41964467a8863a447ce432d865a109c04a432d84c20254276832d293611043fb8eff08ce1ff43b28567098a15242a8c1dd1f3915260208a470ace2db428a83011405145613c8363049a3a44a2144c588821fdc77f84670ffa1d9432f93bd008229c41a08279049a077474890c928860d8c51644679f2626ea196c96704c213b47ca87b710022eec0208c36812b0cb404a8261008229f42ef8467186e20ec1f584c488cf29f42ef85670cbe050453e91030ffa1fdc3d18eff08ce131652384250dd608144ab4467971229c44ab84f703924ee4233432d812a01044d9409584c2159c32f85e309da11048bd8567012a098432f85e3065a1bac10284c50ace197c2f184ed067e1b2440186f50fee3bfc3fe87650ffe1f144dd84fb140638742e3832b26fe2a9a262caa917122bfa196c4ed067e1b243fb8e551dfe1ff43d181c909ee109423380e3030205041969347050a26ea233c4ed0882119c1cc840701cb0fa470e40958ace098432f85e309da0cfc36488030dea1fdc72a87fd0eca24c414284fb01ca0cb40a18145012a14b427b8425098a20d46558a5123c650346bd4095928a0cfc276828501ca263c3758b8912ce218460a8b2f187e436c04a817b169e1c245d887290ea603dc5c1851518360ddc1ba800d16da)) (q (ReplayFast.packedGroup 6 0x7a2112cc670bb907fe0a09138813b02744a14131826207fa111cb5d1ac5030e28780c2843f19fc35d866711160b1c8a1421d80f21bba10bce1920861c02104c441088e26f2100c04f04b9044608893f508be37da0ffd0470cfe2c2a0f2c31f0dce25d20e9d43b22be083c60b41d1814a297a0e1c0a3259d026e1b1938680e70a2404d8f791c26084c0398208837713ac0add3bd02b506961a5800483430d1401740dd8ca60a4c06e825a832f19f42464193861e07ac1a583b0831717c426341738dce1652061c68325d6030a0b6c34b03e205669a481f682af199c157864e80e316ac03a80710bfe30d421583b3041e00ba09bc2030eb65172068c0d10565046e44582ec816b0ffc017405d80ba28cc05a8a31086a055a02ec93f00ba4e8450b405d823604dc02e8a32826f282c32d811b127e04544fe93cf1442155c9d289ec823728a405a8435146102d649f811b016a28cc28e8a170a1628a443c8a0a823702d45198679273e24fa05ac0b5026e27b44ce811b250d02d6505893f016a1fdc2078e6313d9055e02e8a28826f04dc40486f12206267209bc93f28f60d3479f411b8fee02d62f48e19127e51ec1a6835113da02d451089050d9a19bc50b40b59c323bfc05a89fd1c9a13b450540b59c32507450b893f28f60d444f680a5111e3ad46728ea280bb046c4f6805d026e28840ae80b51c66285c505866f09de3e3a09bc93f026e0d343cb8a0a826f046c79f89ec80bb046c4f689fd00ba28842758ed927aa28c202ec11b13da14b4365815d00ba055a08dc93f00ba08bc510405d80ba13bc50540b58cb6282a02ec0d72312282c4fe8a170be219bc251805c80ef12c4075406f809a0b4c679405396de34ba01cc03900a30c5c0788b3880730ed42dc8039062a1ad43728435167201dc03780b505160cdc5df811a80730a2c0288e7f1cd604f401c82371ae6421435488ef2881014609b8e8707c60a2c33386bd00a641940ac816d0f12121c21c805082db0f8c21a84ba82d308ec5e7415f90d20cbc81d415b8bc20fac2f586a3040651a4206840b0a6214d411480b3079a074a09dc1cf004a504410685d71e8a0824a0041358ffa202c711412f8f421e8c70c87fd1c4504b63038b5e82571b6494a8706824b04e4722411b82e6056424180bc823304d49a6401f8d72007a088c11127e9045e26b809f20660a4c327411188b6518a087c2ed01b1042e1aa82870ce2156a07cc66f088e39043fb86c70b7a170476940f7877607fc95c40eb839214141c840cf8cce0f52061c6bb0a6502de9e88466816b00b40e840af86aa3c1a055c3630771026e14484c480d701c40354093843e0102045c1ff22dd01f633e84b500ea03fc9f04063812a264a02cc04f0d31015604883210d69011e2a7863f0c8e0c7435740338c6e0bd2018c67d000e1ac2013c3e702d1001600280471bc62df46698199000a305464a80b701163682002cde30062334c0028d2700aa3404064807d004e35ac03192d4804f00cc29680271bae0f5c60a8ced00b211a495e841f0be61772013c0271bba0014693846d00b3016403ec0271bba015403e8d008063378c01980931bae009c6ee80051a4e11b42968055182a026c0cc81bb192a0f741f293e70061026e0138ddd00aa340400280ab1a4d024e01980271bba015468080051a4e024c04d80ab9ad614bc6f0840527ce438a04dc0330a5a30540cc83d70375024e0138ddd000a349c02a8d010192045c23484a324523744074871f0f1649cc1c488828067009c6ee80551a0200cc02c807d88b60e7c6f04059800a349c02a90e31a0100ce0138ddd000a349c02a8d010192045c02184691bc611b46eb803301d21c7c02c922700f901660028d2700aa34040648117006603a439187af004e377402c84ae8067009c6ee80051a4e11b46eb846900aa00cc9f34027804e14f46f140638e32056c64a402780aa018c9d780051a4e015468080c9022e35ac64a856308d203e43938f630136024c6e58197004d026e0af8d6a81270f8c061813b009a001469380551a02045c049803900f22f0c1db8e45001a363c6c18bc10316334a049c0051a4e01546808db71f823ed411a858c80c7018c2348c95000a349c02a8d010192045c07c87271ec6498c66992b71bc5018e6f180630186212a031c3e3182a12ec84a80631bca02c47d440639b6e35ac16b80551a02001469380430456018c07b8dd1079a02aa031cdb700aa34040028d2700860f4411580f680ab015405a80051a4e0334049806301363742031c06300aa001469380af1bba48f46f180ab8156375a057c5531cf5026e02a8093000a349c06680631bc6026c02a8545192a05e46f080c300c604cc0028d270086047491e83cf08b2375c1eb8417009a15c4171409380c60154049809b8ac63772049c0550ace0014693811d0126334c04d8dd1079e1cbc3d78459015e0f5c6eb846d095502be0028d27023a024c669809b1ba20f3c06780370e56015406181330086013405782171d8d033e02a85451bc502be02a8c950ae2378a04dc055182a0f746f185450add024ea2380af1929018e02a816b1bc601542a280051a4e34ec066806308d2015404d8dd7192a01fc6ee80051a4e1de43938f6307ae15c4049409b9a76033c6e880631bba01542b5800500c6033c6e8838b1a4e03346ee84690ef2) (q (ReplayFast.packedGroup 6 0x29ac14283430cba1f1407981dd01522bd42f0910308461ff43fb87651caa43245b682ad1e2a289c17f830706e6032c1a6867f130e010c57985e7253a182c04385910b26052457787350cca1c7435794af01d102a63e58343053a041c7928f15144e0d3413c94431ea2261c0fd93551d2202840548a990b022b5c12783a70cca16bc10e41079e66200c21a8aeb1ee609a2079ca6b01e63c54799880322062bd41a181059f7e16ca079c7c5069a088c4c38f9d15ea010c0798af2808717847938e77008503ce1a1865d0bce09341368c4c818f2b5c062d0ad269d02fe2a88b6c81670a0c9ca409180161baa01ac007006a3812021c5eb1531008e0158023020e235201bc7c70f8a15b48c79382806b14b433e803501ea11a402181bd08c202cc35a86ad0cce126c70d83d7006e02442088d110222438a01bcdf9017e031462f8037059e04643ca8d10816730fc058803508d202460de80f5294e069c0d14043808635ec296803501ea024406083db0a36466a048c00d085a00d407a86b71b82066c85f4043806a03d433e84690d6a1ab424d8cd11c3635ec0cc818f012200de08e80431c1a37e466e8d41001a0f4c01b80b3019a08a47fb409187ae018201ac091027234b407f81051af600d46e080f30ef634b423481ad033e0ccc0954035827235ec7028127012234b408480ff08d2391492d9005234e36246cb800d1c1a00d402280b9190211840d694a6812304e433e8d2d021203fc33386ad1c0a35ec0938117012202fc0068cab19ba0ddc6f881ad08c2031a09ccd2d032a382a095ce051a8234440658df902220f3c87341178cce10bc80986b081a3032c7d79388817b24ec1a7894c80bf1a74348805f027204ac08b86a909ea02f428b850f01a102f61a580bd031104e602f84f506964cdc0e740bd8d760af435282b3089602f2095c4f100bd006e35d832d0035034635d933b01a20af40ab84d70301049627f8160822f0fcc08b86a100be04940958317062a44942a384e103d62d22095c69100be00b435d80250036134426492ca824b13d408b86a10a8e073a08bc4f5022e0fcc244411780be1a4408b84d50599045e27f85170dd606640cd86bb1e9e184c2ee405f80be520c348805f022e133c35d94870419045e34e86910d76129402f81530302045c02f815309c2175c0b08653027207240958e110dd6269c28a41178d76017c28b84ff09aa07d202fc6bb022e2c3c092869d00be0c4c188829305be0b8414a81c703b61b5411fc6bb17ba17720f4c94912aa21e44a541dba88607dc37541c785265004a0981cf09a6092a02fc69d0d221aec2528117161e017c35486a70f9e076c90a836b038e33ac0f482671f3a53120f4c949126e249478c8974838f071c35d92bf05361dcc81841db8d3a1a4402f81c70f9e317c35d86e70dca503c1d484f503d22c7c17c41178d761a4434e84a509ea08fc08b81ed03b5045e08b80750d3a114435392bf281d099e13382971bd2116c681429788ba11646834267963237b208bc4f5022d08363e994c4822f049434e86910d7612942258b110ca608fc08b812a83b7503c25c8ece8257391492d81da822f009422886530d764dec106824703da0bf442f8365022e04ac26d8e5b03e904ae0c084e1281a175c133411788a21aec08b84d50256151c0c0423f88a2114c04f80b5039e00bc0c0808f0a8e1d2a02fc15d00bd07d61df86ea80bf07d402f8f0083eb21d4375854327e1060e14b83af06720ff41ff8299005d049609281830dce13d40fa823f279e39940e7937b18bd08fe27a81f525d61a7434886bb094a060c3738125055e02ec35486a70826036c58d92bf267e1f3a0fac69d0306145c35d85130db213d434884a50dce061c26b8b0f031204e47528f391cca1eec62f41d7a79e02120e3c6bb08a23e8a0c1c69d0d221aec2528875298a1bac0e381830a8e4bda0e3c875298a1bac0928119038e1f3c0c4854726f608fa0e3c125038e018412441c7823221d4a628188824b21d435d86910d3a1a9c09286eb298a071c0eb82c3039e151c0fa8188838f1aa443a81250dd653140e386bb161e135c348869d0ee6446435382af0176054c485845116223a0415c8009100d0ae63e7921506d649146e38dc919f2116c15c41258d221aec34e81c70ee60abc09284d1099a2c3c99f829a824b071c35d812509b20b12092c6a9038e054c15780bb0dce04942098084824b4cfc09241c78d221a740e381870d761a9488c42b996560bf42b289bd14923c6450241c790ea531434e82c70dae071c70882b8838f531436b854d0d76177435d84cf049e0b7c86181c6858f0b1c43a8a6729890b1e43a94c50d76132c162c6d50bb90ae609281c7838e05fa157c4df10ea53140ae932c826704cc79c824e85170a2483c930526b9002e187800b069641e205ac39508a602d2005c00b058a2cec181830f00160b142db867f0cce1acc30c824e80170c3c1a5800a84b70a1440588090fd61bc436f42338d061b9c28186da81ef03dc771907b01fe08cc19842579ca625ba06fc6e71fe103460c2818901be034211dc975121e09a20b5d47d260d053e4c3894d021624ea067c17902d6138a051c67d000e033a040c3631dda0834040814f0146392211bc081003508d69878084826f1034205813724f908ae2ce8608844f14946be41e98c02) (ReplayFast.packedGroup 6 0x2cd40fc8d65008e033a04fc88b16f2087a03dc6bb013e017c59a807a813f09e4006401ba92e006a03dc1f90fa501be35d8b3b0235006e09480bb0676006c03794c50dd6017c8b28b3503f2063427f928f16760362037c6bb0cce01bc18a830f10de054c0cb8b130c8a520a00dc12901760cec095806f061e01ec1b5815329061914228825103d602d490b801a80f702ec094833f025601bc35d833b1a5201ec04f80f1061e1aec33380c905620b042f786950cf637cc45480031b2215e46f58e8f281d032668483170cce0cec7358d850c8e0a9c3568d9101a6092204fc30f0cce1aac34b8b070c9e0b04684828f051a36141538d9118ce129a03dc0bb02520cfc03783430676055c22886450ca612f47358d0903d6039c064809f00361c6469e807b0295055e05d833b01e30afc128406f8cce0cec59a81f900de36ec1bd83791ade003402385ef019f39fc0678563254101be59a81f902c2055c0a9818f25ae06cc761847f25422e1c0788e5707ce01ba0c7c153033650aa0abc36b0512222c0ab4161966a07e42799165031a13fc1b5828902af41b48388f1705164ea467b412b825202ec27886ea8253525c0958129067e2552095c12901760cfc0ab8155148a4f3c7298a69025629d20abd3d10175051e227804f25c904e627784eb04d104ae5cb8a5281cb03942ee412981760cfc7298beb067e02ec19d8129266e1ae43338867049e180c43084a70bba03bc1f4812b2852139c2ae8186825709b42f087ff0fee1f1477f860d0bd6387451f4129867e178435c833b02521ffc3e2824f10c209b41018a3a825302ec19f8e53149e04a413489ef03de036a094d3cf129102ee19f8343017630dc09489ab1c5e2332094c0bb186e525c4d885e1067e0d0c09489a302aa248205dd4971362178419f834301760cec127826d02560dc409c85e90bc213ac62d412ba92e26c42f4833f068604ac05d4139935610944d18b8b0dc504ae81686e282530cfc1a180bb17121b8a093c4eb1da21bc477a8f92823f1b1436386211c41033608f87090e3a1d348768663019a1c2438287290e621da40ce8147029219dc2238283177a17349d940758ce604a2036c07500da12d421b411d89da41da088c91910120d047958f291c61041e174804a820b3b44378852a817b250c4b9897d013a3b32025d01f010a51d40828111023a148c0838093126a02f4025410788d2139c2f585e10126041c19f94a502ca1fe410c87ff0fee09c413781bf0f3e1f1472a86a307a6049c5c4882d10624232093c5eb107224ec9b88f250b9e04da08ec4f50223219c082901f010a044449b893b036e24d2088c105203e021404980bd0222012e046894712b2257414385e1067e196c220804b0fd1044680f8085011a02f42f5910916be3d04083833f02ca3724136834b06321052083c949036e253205ec34f017a251c0db8948820b51d44a1896512e604144c28b8101262552082d01f010a25cc277917512fa2ccc0f4917f206d03ce2fd8f3b0d4e4ca2063c35b2661031633c86e71dbd02ee05d89a8817f07ac0d740a98d360ada043c4090ffe1f2c3e384691dfa22a42c991450fc615fc97c83fb223a2d12021c6b300be1ab2009c04300264f444e94043808629ac19f801313a609a4a5781a48087004c9d1401d8aaa024a009c29d0082021c57a91030ffa1d943ff87c50f8e29ac0218243048a17242e182850686197447988f7003a03cc05f90c916da289c18380a9018e0014003824715ae00341b99017019603142c892f915de4a6c579934f10ba112400940c585f6031457940bf810e2bd488187ff0f8a010c2e485c303ba119407982a503ba021c57a91030fee39543fe876d14d6010c12282850686164487a8aef0b262bcc2ff867b05f6162c513822303f64dc477b82db05b2047c05f40f3810e2bd488187fd0eca1ffc3e28a6b008617242e182850686197405982ad144e0774054c4650b220bec87a8c5915e500760438af522061ffc3e280430b92170c0548af3003a289c1958986803b29ac14280430b8619741a18087003a405c57a910310061bd43fe876d0eca09142e48301219202cc77b8381023e09c47fd877d05b60b6405fc67721ad02a653582850086170c32e8343010e007480b8af52206200c37a87fd0eda1d943ff87cb048a17240548a27060243240598ef7212e19d41c082dd023e0b6c13890d708de1df42be40a994d60a14021865d0686021c00e8af52206200c37a87fd0eca090c2e488f701520bfc1c0838316da0aac138811f1ed23fea054c67f010e2bd488187ff0f8e02a405f80c798921baa05fc6b10d6a19942c892f915dd02a602185c3010e2bd488187ff0f8a17240ee8269295e1ad42c88464803b021c57a91030ffa1ffc3e28a6b008617242e182850cba0d341118f2715e6031c53580430b92021c57a91030ffe1f1411185c3069a3c9c57989870ffa1d941518a99040651741b9801d0b222db46018aee810f021c1348a6b00860c045138fad15e60bfc1a1865d0b861b0c3fe8279050a0a7442e8ad7049e001c0548515130d02a633285af1139021e1a1865d0086170c36187fd0eca02fc535404394d60d0c02187670eee1f043ff8f251e2a289c8818af50686041433f834d288617e414e81dd1d222db433285af073a0bfc1ba889d0dd2128429b8aea8087))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce063804a80b72184007401f801a528a007c01f001e259a00fc00d0112021400f895924ae1fdc70c80870ac1003e00780412796003a00fc089010a2594039895909de015c04789670fee016c77f895d1c3a0fa400f407392ca256c4ac843f01120214251807312ce19bc04f84ef026a1e9423883ab025e51fc1cc8f6100d225840ef896280e7022400782e91e2603ec69240338c06041a007c00d011202144ac90c50ffa1e943d184ef0cb6022c4b386b90066248c33380c1059e0d940398963001e256c84f867303f9003e35c8365001e4cfa060c0331246022c4b38603011202144ac84ef0d72251c49a8b330cf2256c1a585dd07ea0fc499b823680670034044808512b2431440186f50ffa1d9432d808b12ce251c01984fb126900ce4ac800d050a022404290c50ffa180c3fb8eff0d7200cc4b1885d12b64ffc072895c817f0fa42ee403385e61fb41b286790d72022410984e5017e03cc0198b5f161502fe3f68213222a1392045c94706a20034044808512b2022c862895b0fee19bc9084089811224d405f89470182259c04f80188183022449a80bf128e0a1c00686e7203e519473a895b0cee22cc4ae85bf12b102fe4ac8089126a003421a89650cb6528c3fb8e19261603144b34089a6b2022204fc65b12b10226044851f12cd02264a383510112257421a8965001a45944ad866f0abe2562044c9470112248c187834b0182015c1454089920e015c4ad40879c32395478f949312c602244a340578116015c8b280d3013e02fc49b835312b23bec04380c8817f022c02b916501a6027c00684ed023a243c3fb89351dfe386458a83530b8a19c436789471246171ca4a87f2813f003449d82690cb64b0c008894c810f10d440486f1001a25cc68c801d1249015e069809f001a021c02b8963117e25c202bc087013e0b3c05f929b00ad02fe006890f019213b429d40ad8aea0682043c00d013e021c487857712b2030408e82910fee38640568ee4810f022c04f808709da00444a440878aee0c6c21280c080af027c045808700ae25bc05f80ce80af021c1a8800d0dfe015a043c08726b2251a02bc0d3001a3efc3ff87c70cb2178c04f82cf011625644b1935909da251c21081450286084c17d85ff0b222e642b6839b03ba015c9bd84f71b2e2f5c0a384a7052a1a32069c4250115033e4b0810113210326006890f09da25241a889dd02221fdc4928fbf04ad030600680c1121e13b44a4897106a2044437f8257124903064a3895912c602fe336863a810f021c9ac8950810f022c167800d1f7e19649ac8087086a255204fd35901164594045800d04d2167c32d88bd086a2612045c08b26b2027a058cf1f0bb5027e042809f0052023c3fb8e191dfe022c0588f1f0f86527c29d40b1810a027c014808b001a1b2c05886eb01770d2400240b1811e1fdc70c8f1f0f8617dc4a0409fa276022a047c00d218a3efc4b7904d16ee519c492408b810a003404588091c5a1bc404f90c512920d44117907d04d20504225888b1222042c49b408b810a00340458029011e02c477e811f0fee395434f894d121e251a058c6cb242a1b440a7408b810a1b2c045921506a2222c04f87df0162254c4a340b58dd6500400240b19e3e22a417d8fad0b221a8c4aa408b801a3b9477d80b1218a13bc3fb8e550116512c4b1408b88961434719808b028222a430d90911282222c49640b192e208444ac409f801a1bc48628949124a0d4448c408f80f60034134859f13063b9c862407b801a0414117880922f901c600681050b6901ae7f982ff254224c418089450cfe1ac433280631f8e004a02cc08912f501561a3800480a71ee4401852a808f05042739014803719e43019067211e0d7c2898106801b003400d801d803a418a00dc041001b04a405d833f0676003400d804700a6004c52a8e5314ee2e5c52383ef25a21bac302824f0bba306c597825903c1014e029805504d213ac3688e531012293c37889ee80ab196c277879700aa29a4a338a650bc6429482f88a90ce23ef410989e880ab18c492b405381b61e5c5314047a96202ec13a8158803704a405d833b06e20dbc1b6801b242a07c40ac830f210a04cc6a8829f1ac9006e19d824f003604a405d833b053e01ec0e28053008e05a402a405380f603040e280bb0252006c14f800d06860cfc19d830f00c2057c111930709da014c02c825514a10166973825100b223440a6818680a7199c14f8061061e01ac0e28315069a05bc0bc8251266e0ac40388003011e09ac8fa81911eb6014a047c5d50bae023a035c67b0b5601ac356408f90c209e418780c10cce177411285ff115252ac8cd802b10ca1ab4070867d0fae0f140904071809e027c0478071005e000c13585d501620c844328396813f09740cc8c4680f702ec094801b053e0db41b8833b17623594729825118e64cdc4688a2f02fe33140a6820080370db41b8800d025202ec19f833b039213dca17801b00f6358404f816d260d027e276816d044501ee37481c909ee0d3418786a704464c1c434831f09da0d4c0b58d7913e201744f385930a0a50c40e988a8803735946bd830f044613b4983400d825202ec19d801b06e20dbc1b6834d0d7600348b2807b167641b405f8b6280f74d4c90a400d80f60d34375800d04ee027c90a8153032e02d425c83b6816b) (ReplayFast.packedGroup 6 0xfdc56787c310121bc40b3801b06ba418404589c509ce4132039c04b00e60034033815326a24f3c37581a480e701cc033801b155e294c4e28907279e2b3a039c01b04d200ac8b2800d0096025c375800504fe006c5678a531e3201ca04bd3a1009501ce04b89c48057006c015806712e6006c0398a0f159e222c98789c514a602761a8811080e7006c07b8a0e805700ac033c01b04d100ae00d8a0f0056006c56793cf0097006c4b9402b80362abc365802b0dd653144b9801b275a0494529890702a6064c4e2402b80362abc006800500964eb4015404b801a00141a4801b155e294c48380e7138900ae52989070696271200dc02b00ce13bc04787f71caa1ff4006884f10a6006c18d865b017e02744a190491d520a1c1218245009626548278441088a110c898404b805601cc05a8603017e012c03384ef011e1fdc72a89430036003418d809d1d52170c824814101a6003c5c494811309012e92f804a817f02d4039802b00ce13bc04787f71dfe4ffc1b2898524be110405ecf93001d02d6039802b00ce13bc04787fd0f4a1e8c006801b0636196c4be80bd087e128c84f80e30fda0d9405a892f050a21744ca8e1309ca0eac07a8472816b0d2c84240738056019c277808f0fee395470c801b0d3e2662015c01b00ce13bc32d8073016a02fc0158af4817f019c05a80bf1e961efc00d822f1c962b8a05fc44100ce02d400d84ef0cb6003411786c50ffa1fdc77f8f931552029415187d90bc902d605a83670d0a05540398067001a43143fe87a5017e2a5c95393a115aa128c5808af11c2613941d580f5087e11ca05fc06708821ae400d865b0c0602fc25f40b582aa01cc03384ef001a43143fb8eff016a03fc51240b580ce0554039801b09de2ccc9d08ad517022a3a039d3cf0cb6019c277800d0d8a1ff43d1801b00e602d457180c594f251fa05ac00d00ce14b4225851107e602d2039c06709de03ea015c00d01e21b1200dc00d00e6050401580c5018e006c4aa40c7818e0316015806709de196c062895514d205543628a4528b21fda062c093005500b621f91768057019c277865b0d8a1ff43fb8eff005603140164101814a44ca062c7a528da031207fc4411f262802016c06709de196c4aa8a6914fa11047c98e2500f60744522402b80ce13bc32d852d0d8a1fdc70c8073028203fc4aa8a7d0f863c7c4f8913306c639dc05585ff25ba00ac016823e81ff019c277865b0d8a1fdc3fe87a5018a3bbc3299482818b03144cc40f788964972039c0f700ce13bc07f895516ee1ff43fb87a5018a266433c835f0c06490403940c58cb6015c4be843f018903fe07b80c780ce13bc296865b279e1b143fb8e19018e29f43e18f1f13e244cc73b80ab148a391c52f40f780ce13bc32d80f7130a29a436287f71c32024c57a835d0a5a1f0c78f8a252266423c1488dce8127180c04940f780ce13bc32d931b0d8903ce2de905e81cf0d2c004821e81cb0fcc01684f31cb607b4949825304990366187828a818b38643378f0d042e1f0c78f834d0502250c23c899480cf039406280e701e6196c00680f701b21b0c3fb8e1900ce13cc1fc8153280e086c07f8e47148a0d447a38fa7154903fe0068a5f06a23e9c7a38ae080cf003432d86c30fee386421280ff03924c3c08084ed00ce2914547905d0841040624e8ad481ff51f47238a9681b3039421280e5018a4d4c2f180e501ee003406280ff01b22bb40088e5314d204444e840d98bc616f42e1811d117e1fdc5508f2d1ca6036207fc00d06a203fc45f801114d103fea368a4481ef003406280e701ee17049a980131f16047207bc0c501ce03dc9a98af481ef039c2128b8b155103ce9a980f309da51b407f80f7063e29f4599807715c503de00684ed0cb6243ca3e8019023a291452f87f70a1203dc31440ff801a13b44f88a3906a2243ca3e811d1402286c3fb80a51c323b9451a40f38cb62bd4512801928da29a2073ce2f018b03cc37380c51fe225f2062c0e701e603144aa86e7001a11a43f680bc81e7039c006899900ae41dc4be87f728fa38644c28e4703b2003a073c4ed130a0904276898522ca25f44aa80e7125e241c1428999203e4cf4459834d028217ec84887751329039e276898501ce1b9c71c40e792aa196c4cc801902da250a072c0e7001a039483b87f703ae3bfc07380e515d202140aa80f281cf039c53780e515fe03ee006907701e327743fb40e781e22ba400680e715fe1bac002834713ae171411a8a2a81cf03940788ae9001a41dc3fb8eff01ce039436e80851fba03ce7ca8a9c81cf0d8404240e589da2ba407880e701ca13b457484e714de03cc56d928d281103ce0738851145503c66d1804081cf039c07284ed15d20fcc35d86eb0dae1772073c4e709da2ba4072834d01ce2b6c04293cf06b22bfc537800d120e00141a589d681cf4a3489d888b15fe039c53740e589da2ba407281d715fd03962768ae907e6139c0728a6f0d961bac0d4800d000a0d2c073c11113ad03960ae83ae81c3318420340d980822912069c51904bd033e0a09302802b14140e483630029031e1ae9289206d02068b18896802b0a2400a81090d163bb40408231061a06e424f84990142351a041c67f05f6020c7ea8fcf0851030607f81b4813f021427789748117059c0c14089801a0012043c7fb001d)) (q (ReplayFast.packedGroup 6 0x214277892500660d2c004803e802f00cc00680170fee395405a80450b9217a4023803f069a044c01d40b5801a005c3fb8e19006613cc037851f0167178418d800d126247cc75c86210c5a19bc80b9361124d01be019800d11160d2c01f8005069a079406c8eb91dca152a022c00d002e1fdc3ff87c50bc2011401d86210c4e196432d9161008e0d2c8a9896e808b00cc1a68351008e00fe35d888b06962cec5b1403b801a005c3fb8e550d7600cc01d8141065218b49f7804711160d2c0228b3b12fe0d945b1403b807e00ec022804790ce24c2022c469001a0114019403f8066003401f888b008b0d2c002806f0416024201fd139124d00ce01f8867006500b60068e551e4a090c12285c90b86389c3ef87810ed60a1c1a783011596152405990c9193a0e0405c80cb0442052439a87390e6e1c743a3876101d2078c139802d0456435c763804505b100ce006819d008e1b143fb8eff007e00cc1a780b5063604cc04280bd04661b9c27b8dc1105205348b9800f08aa03cc6968e051252249c2358f92826700cc0ce8047069e00fc71387df0f7e1e6c3c080b5026604dc0c188171032003436287f71dfe067e35c815b00b504de019819d069e389c3c08047001a1b143fe8765056904ce00686c50ffa1d9415a8928808f06740198e270f0202d40068047026613ac494802b0ec61d9472a87fd1c7e3c92099c047063600fc0ce8033069e02d40428233029a03cc494943d124d011e433803f833a00cc00692c3007e25fc72c843f12e900fe019834f033a389c3c0800d258602d44988301070209b4143803f001e011c4c380b70d8a1ff43b293ab16d902de2768974808f38cc0238e34807f00cc1a7819d001a4b0c143803f22ca027c0ff9014807f00cc0ce800d2586261c5c08974806702d448f8033128a241c02b89388067060c18d80b7127208cc04280b5123e0a1440d819d001a1784881803f0ffe1fdc401800f00661e7c3e28e550dea17ac1a68203202e3c5413885cf0a9204da05bc0b5123e02dc2f09103007e1ffc3fb800f0f3e1f1472a85eb0066180c1a68f150b9e51742c8840b07560eb42c4894081e71784006819d050a405c0a0910310061bd43fe8765016a02f41c182ab037a038c062c4f7030102de0ce80f1001e04cc2ab8867127502d605b8937016a24ec220800d033a03cc0cf86c50fee3bfc7c9803f001d02d6006819d016e03cc0cf86c50fee395433380b5127228dc23e828102820ca401f834d006502d605a8085001a067405b819f0d8a1ff43d180c5126d02d605b80f30d9602d471c419f926e13bc0f7808481e702dc49b819d0636003490a894500ae24e433793ef01e604ce0a6808481e719bc27780f31e6902de0ce831b001a4b0c1a782870266067c1b5898712ea11042768e5d0cea265c1a58bfb000a07947c680b6833f00341a58005033a04cc0cf86c50fee395479285c902020034127826d02c9067e00680290dce0692099c867033a0034961834b000a079435d831b06d63e3402f8b41166a04ca0cec19b0cb6196412b41838202060a0cdc65b166d021e32d865912de015c4348bfb12d2217c2c8808712e1065e02b81e482672f740994177884a003a0b8c3a5005d037e07893bd001d02f606f8e2f203e1b9c414852d029a024c5b384fd09ee02f413485e105fe14fc73486650cae1ad42c88093003e1ffc0b885d9006e01720b8c30113924f4c4d440bd85fe14fc73486650cae1ad42c8801f01121ffc3fb87c7017a0c1c180805d25f20a940cb8d1102ee05c46bb8cab23c635020cbc5e109da00dc4fa40bd9dfe082405e819589da24920c9c4bd09d6149c70540e18c0e0382008c1e70021002e00580108147028c0084039807200420c8c6072989063e22b8010831b0bcc0084183842a00420bfc607295d05e624b8010816f02dc00841738a2a00420b7c38f002105b6449801082d710040084169874600420b3c27d00210586471801082bf181c473415d908e00420acc27b002101a6034801082af187c0084155854200420a7d4670021053621a801082973d0c008414590ea00420a1d2d1002104d69e8801082671f4c008412f9e260042095c5b1002104a67d68010824b17dc00841219e62004208fcf610021046e174801082171f6c0084107914a0042080c6e5002103fe30b801081f717e400840f98bea004207bc279002103d621c801081e3109c00840e78866004206ec4ef04d1034e00e8040818f197412d40bf8dce3e0205ac6e70709022e3738c3080ef00346264073801a3e9a011c68b004501461a3805080e303741be4067801a005a025ce610c6500ae19e84fa804b0094a08401b89d601c2008c0670022006c2128a848023012c0088067001a006c002834b06922714529802b00ee2aba015c65d0056006c483943d159e26bc507401180e60044033407380ce006c4b9801b14a605cc03983511df501ce00d880906a20b2448c814126062712033c06700964e84033804b0056006c06d8acf001a27cc0828a8510123c7c0804067803625cc03393a50115019e00d8aaf0036294c033808b02aa006c542802b0aae19740398e53158d022e033802b09d6022c571822f00e2297c1a981511895022e033802b09d6022c04bc00d01f1022e00d8ace80e7006c4e240678036036a015c00d00ce01cc015801b0096) (ReplayFast.packedGroup 6 0x61408c8a7280b71ae41a5808900b6139c99b8603094e03bc59a888d030d016e00685e10d8e200c37a834b0cf2199c35c93370c06093c253826d166a141c17f938c80b30d2c0274017a81e0f741f984f50d76054c9a9948301ae18f43228ecf01c204b4729801680af4bb4954820701fa0cc202ac2fb059616ac03c808280a30c3c14493730015013e7c6800480931bc408290c504d1011e7d580dd0ff10116455800880871784275812728bd00fe43c8268807338bc0044037825e145c004403392260da465e402980220022012ce1305f6160c165823d2251008e0da8008801f17a4866860c801300940a2800f004a0534042808d011e1fdc77f800912ea037c0094009804a0534042808d011e1fdc70c80230336002402b87c31e3e00a401c8e25016100a601f894a801f00940a680850012003435c80f9020204bc0aa802912a225247df84ef0fee3bfc019894d1f2a011c7f6800e806700347df88010de6009407c80091e1e392c4a54029804a04047dc4025804a024c014803303ca3e32019c025001a02ea014c023001a015c0cd94a300661fdc70c930b005100ce9ac80248053507449c40258bc2008c004800d1242197401289570bd20cd4022402580121ae401280850046248488188010de61fdc77f87ff0f8a1e7c410882510ce21844a681bb001d009601180091242440c40186f50fee38643fe87650cba0034012893321924c2c18081dd12ae407c1a68f0b07010096004851f12ae17a4011892122061fdc70c80091d820112011c00d0012009402789511f7e1ffc32c804912ae1ae401985e10046218401b800e804700340048025009e25447df88010de61fdc77f87ff0f8a1e7c02489570cf200cc41088250cce16442c988a90bf616249948051010a008c021894d09d6067a011c66700660024012804912ae22a42fd85892652014404288010de61fdc77f87ff0f8a1e7c4108825004614fc06194350052056c4a640518dce11548ce404f801200940248957009e1b9c028859110d101460428009004a01445fd88a880a3002401280330bce252432d84ef17fe3afa027c009004a01244ab86790066178400680051292196ca5187ff0f8a013c2c885a51152179c5ff860a809f199c35782bb21e90126004802500ae252c3378033001a252432d881c8067002401280330072255a022c057129500e601c87f71c32002478f87c3115204a44994039829a0214004800d218a2522019c02500120034080818d02aa19e4002893312a23efc3ff87fd0f961e94019894b02c203c433b88a90786003c0b580f5022e0eb42c084a11b7a0b5423b4033814601b40b48158804b00e40068347000a07940cb8033004a1af4028810f008a09a44bb865b0cde4fbc1a6914316b101160068347000a00cc01c81e5032e01147df811d21ba25ba022c5e90fee3864760930b22ba24e201fc059127100e6006803301263e3402a4033868e00e2012c2f7004700cc6d18025010a00cc01193cb09ce023c02b897520ca1fdc009844102823bfc2604033804a008c00484f5129a002401986b9010a139c0478949007e1fda019c00900ae255a012c023004a00240cb805712ae1fb41194025804600341a381970009008e27b84f509ce0a74004800d010a008c4a5894d020a1efc024808f12921ff43fb865b0f463bfc84f8f2f1e460fb40684023868e00149e58191007100260048025008a0c6c0f280c902ed00260128023008a0024006801306a2065c13489770cb619bc9f7814c804b01140118f8d010a0024012898709d6023c4ba87f708823bfc7c980f1001d00960228023001200cc02d80570121008e022800900661ae43738365267e180c43085dd004a148c1fa83f1009e051c1318b0f0045011e82285dc808b00cc3f6804700c60114006814d06a2174a031c04700120034002834b013a065449440478012261c05b804509ee00244c3885710b60114006800500660d2c4988047050a41344bf87f709623bfc0318501001e3e5411d40639c0a003482688030dea1ff43b2865d000a0d2c296855900d606f40a681cb039a0aac6e0838705ca048c137827108623832023c447001a24c432e8285209a1ff49a789972536018a022c0090076016c4c38047008a0214430819280b702141a8822f022224a2023c045001200a461f4045801a001401d8085001200cc273817502fa05ec02286390c9a2da45ca8bb1165e032c0e081bf23f6434c384822f0e3a24c4074904d0fee018c77f93bd001e029c97e8047167a05c405640478a4a311a022c00d000a00ec0bd817d001205d42738085008a14941138d43188632b468981c1037e032c03f91fb21a61c24066822f0e3a34bc4bf80e90946018c70386650261011627380850012023c02b89750fee261c01fc4411dfe3e4c02d403b801a0692004d44b0076021427988670012051488187f71caa00cc006803f008a001471a8046807f440c3fe85e1050a197401f899712fe04344ba404789e613e48b4813b02820d348484045832e05142f080090cba079401fc351120e01cc4bd403b90ce00240a286bb0a5a3e341f9886109ea057c528809d013d005e21d818080130514019800d002e002401d834b00de0014406880903ca1f2c3788087003d00ee273803b203e13f4168807101c900ee05988090de2103c4924009802e))) (q (q (ReplayFast.packedGroup 6 0x8e011800100224fdc06d865b2312009408e87f71c323954a4989ab0b8a27aa012ca630032287a011c00f000200449fb8a71145a27642e8834f004205740ee90c90ec61d9472a87fd1c7e3c52010c00f15f202548c48012803f2b6448389d48017036c0078aeb09da2b740698a71166628b400589d9003e04a457e401f850a003408687fd0239003e0008101001e042c0044017888212fa00ac00101e1003e08d800102020114000812f007200dc1b485228003000400440038cca29b2000c5e1001a000c2f5800f29461ffc3fb87c51c32007c73180012616008c72189dd0cda279419588a88003007c000801502fe00ea00ac0170002004c00f8e63001a003ca5187f71caa1ffc3e287fd0006178452a8059002a4c1c50880cf209100567318a5507d63bfc2f5801506562ac401383251599007e00780030002005c00685e1003e004c0108023004a036c8ac804300ca1e6421e84a115620eac0404025803e000400b80130046271c010800307d6003400794a30fee3bfc3fe87650bc2072401284e7005e050404d8ab1261e0d8c52a8181050a0c940718e9b159a3094155402f893a009e8c68ab0804b51a424e8ab08047005c000801f002622c400140218002007c00b8013000617845c5800d001e528c3fe8765003e00044e38a112192077400b8013012a2b2400185eb0cca2c8c2b9401f802e000c007801f001a528c3fb8e19261639542f0802128da1a7c5a840219c32391c00688bf1852390c4ee8efb01b6281433689e5069a07242828a0d0206054406081f6803f0034a5187f71c32391c2f0930f003e22fc61489dd01b61274524401fa61e0034a5187f71c32391c00f8a57015645f200fc00d294614e43fb400fa8da000c00685e10c4a007c8ac865b0002003c1a580db0112196400693031ca6050405f818b17d5003e00685e10c4a456432e865b0c4e18842f58ae5134a12dc4e381c906a245840c581f30fba05040e1800f018a09b412681ed07820e9401780ed03ed007e32d801704d1000e00b80030042005c000800300260034a5187f71c32008c00f8351004a39dc987917c804b000400b8003002651b45ae401f801a528c3fb8e192616178475c80730cde137400f80a51425008e00b80010006004c2f4800d0bc20084a5187ff0fee1f1470c930b13f24c3c1b18a3f06a201cc7938a948043196c134401f801a17843bf80731445000e00184250002007c01189bb0cba00843fb87fd0006022c5438095011211042768aa30692291c142802509ee03ac61e8a9122ee2174501929b154d00965238285150e1e8c250846307320094501904f11fe2a9a012c025154e043424e8a90804b0d8c98f82fb004a084c165802701fa0c22011c01f0006022c01d40218bc214a4543401f800651b4018836300660084282803f003e033c011403f8bd217843ef88091e4e00fa011c6f11e96440c4da4021800600c41b181c90042008c9818e9b01890086001803100660d8ca3685e90bc2050400f87df10123c9c24e803e803f003471686f1003e189c0108351065100fea0e8a3d10f62a32019c3630392142402b4031a8da000c21285e90bc200c40a080330cb614a4a3e87ff0fee1f1470c930b13c627dc1a8874500e619ac25889ff0bfe51342c89051041e14140e49303018a070c74d8be6806700c40a08a3b13ea3c6498189b4806300340188a3b015e27d2018c4ed16961084404930b13c500865a58a3a800751b400685e1004213ac36387f71c321ffc3e28003006217a403d8ca926160cac4f180a513cd00c60008f8d00060814523402b85f651da010d46d00023e3400182051481000e00180011f1a0812001c001001a013c1a58001000626e411789ba8007003414280011f1a013c001802100560c04501822f13f500ae0068d1910061bd43fe87650cba4c54154402186a20d3c501400386c601541b18003045e0a140068d190cba2a9c010802b00ea2a42015caa709d634643fb85e10056173c2118141021219fc1b18035012a05ec55181b10cca40340508079006100ae2f0929d064620ec543402189d6003468c87f71caa3bfc1428327212237c42e7817b02fa35bc64b8d091c3a2d6a001c00d1a321ffc3e2865d0bc22a7c2f483511e4e01cc54d4001802e0034049811500b6000400180211c5e26e4520865d1a320a143fe836927422a2c223943d269e27ec54d87ed09ca03f40124021822a00e454940038002016c04980170bc217ac00180210ffe1ff440187c50eca1bd471789cd14c619743018369274221cc56883e90056287c7938c4115cd00868818e2f1399000e71780010bc20082000c0170bc200042f5803f0ffe1e7c3e2820304da000c1f5840d013200ca001d3a1000500fe09c80668007000c00085eb00b6005c00689c90cba346403b87ff04da1e7c439803307d2190a001c017007d000602d8093022a005c2f093a110e60fc40008a3f151226dc142865d22821ff440187650dea00ac4fc92dd04d2043454a4001a742000408a800d0bc213ac36387f71dfe000c2e38164800713ac7918e1d14fd00069d0826d00b6011c29680010d72180c1b4803310e609341328e9103aa129c11680a10d7219e49cf8199035619941d3841f009a1a94810813f0626000a023c01700b6494c04486d9001a17844398139008e06f42018dc90312) (ReplayFast.packedGroup 5 0x19640a78026802f000402d801d06960094a1e801301f61aec02f85dd166a07e2007c001001a003c0178017219207740ae806700ee004a00bc00f001a1d8c3b28e550ffa1b0c2e180411e4a0092003c01501a6001c00980170002006409a8032803300040068031026a019a00bc0010016001c09c8013000a01d4006815d03ba005c018805b00320092018c9a100150066000811f0cca00341a7804b0282050c09a81f30dde1f3406a84050301005e000800d00160084027865b218a1ff43b28135219200fa003d189001100160008145002a000400b8009001a001400c800700a2063c0b940178002002c0068005002e00640838009027205bc01a40178002005c069800b081204e40188097003608bc03983530b5100c6000800b001a04e400b80d316ba09a486287f71c323b94018812502c100c630d8a22802f0004018801301a6002c006800500a6005400c8007031e00cc032800f00ce0fac00b803880a700040188051001100c600980d3002a0064000800d000a001c33e8121069600c403280388063000400680050696001c33e812100e20004005800d09d60014003867d024200c436287f71dfe014c7998f250b9e38740334077800213d4a41845102d901d600080fe80e7034c03d40478002051200cc0470031010e000814d00a100c632c865d006100ce0218065006501a61d5806880e3019402e406f800204d2007c00f0ba101b600780908027003c009406b801e088a033c00f04c10196007809480c7003c0b14061801e1f2202dc00f142101660078a6080af003c5484055801e272a027c00f140501360078a46808f003c2904045801e2872021c00f153100fe00789ba8077003c4d94039801e29da01bc00f15bd00ce0078aa28063003c4ed402f801e271a013c00f159100960078a548043003c543401f801e2ac200cc0190002041c0b740198012000400c801f038a04f407b8dc4803f00040b4801f000200641f18166803300040058461038a05a435a8019003f03ec0ab40198002039c030400b8012000409a800f00420004008800b14e2008c408400b803e036c32d80210016006450a83571335002e000800a803f008400080db0252009400f800b8046002a00fc00106a218ac00f85ed0cda3b943a280c7028a2732012c00f01b600040088a7114b251f4531802382a6052a010c00f000200449fb80db004604a415183a1004a008453888051482243c5314025801e27644e688bf1371008600780db00020044011812905460e8432d810906c64fdc14280250472008454f8aeb00fa05743328495061605040958f52804b0a141a8901d123219b44048efb1535)) (q (ReplayFast.packedGroup 4 0x2b4c31a81291425003e0008047000601ac1a8812922f9001e0068097045e01cc00d89f306a600aa001c001028a0004001800f000e004c0048179001a00c400590c510021bcc72580568007002400080d30032005c0098005000e003c00584ef0cb6003486287fd0f4601d4220801d00621d9400f811f02ba0e640ee84630942000c17f944f002a013200fc2a3006500660028007001e002c277865b001a43143fe87a3002e01d40098441003a00c400c8008803b199c1878ef90dde12849ba907880330a8c01f4017800a0064003400f800e0014007801f002e0066004940b02a602a200bc001002e00bc007801f01a600940068005001601d4009813900ce41340ae86650ffa07743b28b6d05fe1bbc0a14017800e010c004400f800200240118001001e00340058013027241343fb8eff28d203c4010400f88d2001c002806d005d001e0048001000e0034005800f09de196c86287fd0f461e9400b8045094610fc84f947f0732047c02e8019053a4e2c000847508e601a40314019800201940118012802f0004007800700de0044000800d001643143fe87650f461fdc32d84ef00c2005c599843f28fe00ec01e8399023e00e200bc001001a002c02a805921920d3c311901503ba00b40ae8065006d003e003800500b6007c0078001002e) (q (ReplayFast.packedGroup 2 0xc005822f001e04944e7866d0bda3cd4134400780060274002c00100060014005800d002201d40038015147e17c400988091e3e459c454812913d1004e024800a802300248c4800e800f000427580090022001a007c00101a6001402380750006002c09c800d000e09a483b87f71c32003c7868ee514ae) (ReplayFast.packedGroup 1 0x814d000200a400081350012003c8c48005001a000c0058351045e001c00889b71df6012440440118002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31204 : (runProg 6 (evenMask 217) (s31204,get4 s31204 0) p31204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h62 h64 h78 h86 h87 h96 h102 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u70 := (R u102 (R u86 (R u78 Z274 78) 86) 102)
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u102 (R u86 Z2789 86) 102) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u85 := (R u117 (R u87 (R u86 Z1053 86) 87) 117)
  have good : Claims4 f s31204 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u23 23),Z5460,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6526,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u117 Z2846 117),(R (R Z7831 u47 47) u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4330 u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1235,(R Z5709 u106 106),Z1235,Z1235⟩,⟨Z2220,(R Z6825 u70 70),Z2220,Z2220⟩,(R u121 Z3036 121)⟩,⟨⟨Z529,Z4672,Z529,Z529⟩,⟨(R u32 Z1395 32),Z5853,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2432,(R Z7136 u64 64),Z2432,Z2432⟩,Z3357⟩,⟨⟨(R u78 (R Z700 u70 70) 78),(R Z5029 u15 15),(R u78 (R Z700 u70 70) 78),(R u78 (R Z700 u70 70) 78)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6230 u64 64),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2639,Z7527,Z2639,Z2639⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4065 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),Z5482,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2021,Z6614,Z2021,Z2021⟩,(R u57 Z2914 57)⟩,⟨⟨(R u87 Z315 87),Z4394,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨Z1299,Z5739,Z1299,Z1299⟩,⟨Z2242,(R (R Z6868 u64 64) u70 70),Z2242,Z2242⟩,(R u124 Z3093 124)⟩,⟨⟨(R u4 Z560 4),(R Z4938 u15 15),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1459,(R Z5998 u70 70),Z1459,Z1459⟩,⟨Z2448,(R Z7237 u64 64),Z2448,Z2448⟩,Z3418⟩,⟨⟨Z744,Z5326,Z744,Z744⟩,⟨(R Z1735 u38 38),Z6314,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2692 u60 60),(R Z7651 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4094 u15 15),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1018,Z5535,Z1018,Z1018⟩,⟨(R u57 Z2089 57),(R Z6702 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z377 68),Z4551,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1329,(R Z5770 u106 106),Z1329,Z1329⟩,⟨(R (R Z2318 u47 47) u61 61),Z6941,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z599,(R Z4961 u15 15),Z599,Z599⟩,⟨(R u62 Z1507 62),Z6070,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2487,(R Z7394 u64 64),Z2487,Z2487⟩,Z3472⟩,⟨⟨(R u32 Z778 32),(R Z5375 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1815,Z6386,Z1815,Z1815⟩,⟨(R u53 Z2724 53),(R Z7729 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4256,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1174 87),Z5558,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2156,(R Z6767 u70 70),Z2156,Z2156⟩,(R u57 Z2955 57)⟩,⟨⟨Z436,Z4604,Z436,Z436⟩,⟨Z1369,Z5807,Z1369,Z1369⟩,⟨Z2345,(R Z7036 u64 64),Z2345,Z2345⟩,Z3261⟩,⟨⟨Z638,(R Z5006 u15 15),Z638,Z638⟩,⟨Z1595,Z6154,Z1595,Z1595⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7440,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3550⟩,⟨⟨(R Z885 u22 22),Z5414,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1860 68),Z6450,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7765 u64 64),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z950 87),(R Z5466 u106 106),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1977,Z6538,Z1977,Z1977⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7848 u64 64),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z212 65),Z4350,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1265 121),Z5717,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,(R Z6835 u70 70),Z2224,Z2224⟩,(R u121 Z3040 121)⟩,⟨⟨Z538,Z4690,Z538,Z538⟩,⟨(R Z1418 u60 60),(R Z5954 u70 70),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2436,(R Z7144 u64 64),Z2436,Z2436⟩,Z3375⟩,⟨⟨(R u78 (R Z704 u70 70) 78),(R Z5036 u15 15),(R u78 (R Z704 u70 70) 78),(R u78 (R Z704 u70 70) 78)⟩,⟨Z1659,Z6250,Z1659,Z1659⟩,⟨Z2660,(R Z7563 u64 64),Z2660,Z2660⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4078 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),Z5488,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6628 u64 64),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u87 Z327 87),Z4402,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1310,Z5749,Z1310,Z1310⟩,⟨Z2264,(R Z6879 u70 70),Z2264,Z2264⟩,(R u124 Z3097 124)⟩,⟨⟨(R u4 Z566 4),(R Z4944 u15 15),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1470 u61 61),(R (R Z6018 u47 47) u70 70),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2452,(R Z7264 u64 64),Z2452,Z2452⟩,Z3425⟩,⟨⟨Z748,Z5332,Z748,Z748⟩,⟨(R Z1762 u106 106),Z6334,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2699,(R Z7672 u64 64),Z2699,Z2699⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4100 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 (R (R Z1123 u70 70) u85 85) 86),(R Z5542 u106 106),(R u86 (R (R Z1123 u70 70) u85 85) 86),(R u86 (R (R Z1123 u70 70) u85 85) 86)⟩,⟨(R u57 Z2097 57),(R Z6710 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z389 1),(R Z4562 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1337,(R Z5778 u106 106),Z1337,Z1337⟩,⟨Z2322,(R Z6970 u64 64),Z2322,Z2322⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4969 u15 15) u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z6090 u47 47),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u104 Z2491 104),Z7412,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3493⟩,⟨⟨(R u78 Z788 78),Z5382,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u4 Z1822 4),Z6402,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),Z7737,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4275 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 (R Z1179 u85 85) 87),Z5562,(R u87 (R Z1179 u85 85) 87),(R u87 (R Z1179 u85 85) 87)⟩,⟨Z2189,(R Z6782 u70 70),Z2189,Z2189⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z462 u14 14),Z4624,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1374,Z5819,Z1374,Z1374⟩,⟨Z2349,(R Z7067 u64 64),Z2349,Z2349⟩,(R u124 Z3307 124)⟩,⟨⟨Z651,(R (R Z5012 u15 15) u106 106),Z651,Z651⟩,⟨(R u87 Z1599 87),(R Z6168 u64 64),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2576,(R Z7450 u47 47),Z2576,Z2576⟩,Z3570⟩,⟨⟨Z892,Z5423,Z892,Z892⟩,⟨Z1871,Z6466,Z1871,Z1871⟩,⟨(R u53 Z2808 53),Z7772,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R Z5472 u106 106),Z958,Z958⟩,⟨(R u104 Z2004 104),Z6562,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u104 Z2893 104)⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4368,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u121 Z1274 121),Z5724,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2234,(R Z6843 u70 70),Z2234,Z2234⟩,(R u124 Z3085 124)⟩,⟨⟨Z544,Z4696,Z544,Z544⟩,⟨(R u124 Z1429 124),(R Z5970 u70 70),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2440,(R Z7169 u64 64),Z2440,Z2440⟩,Z3382⟩,⟨⟨Z736,(R Z5042 u15 15),Z736,Z736⟩,⟨(R u65 Z1698 65),Z6286,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,(R Z7604 u64 64),Z2666,Z2666⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4083 u15 15) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),Z5495,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z6650 u64 64),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z339 4),Z4418,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1316,(R Z5760 u106 106),Z1316,Z1316⟩,⟨(R u124 Z2274 124),(R Z6900 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u68 Z581 68),(R Z4951 u15 15),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1479,Z6030,Z1479,Z1479⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),(R Z7292 u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,Z3441⟩,⟨⟨Z752,Z5336,Z752,Z752⟩,⟨Z1789,(R Z6348 u64 64),Z1789,Z1789⟩,⟨Z2704,(R (R Z7686 u47 47) u64 64),Z2704,Z2704⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4106 u15 15),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R u86 (R (R Z1127 u70 70) u85 85) 86) u118 118),(R Z5546 u106 106),(R (R u86 (R (R Z1127 u70 70) u85 85) 86) u118 118),(R (R u86 (R (R Z1127 u70 70) u85 85) 86) u118 118)⟩,⟨(R u121 Z2126 121),(R Z6721 u70 70),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z418 65),(R Z4570 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1346,Z5789,Z1346,Z1346⟩,⟨Z2328,Z6997,Z2328,Z2328⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u78 Z628 78),(R Z4973 u15 15),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1557 32),Z6110,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u104 Z2497 104),Z7423,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3500⟩,⟨⟨Z811,Z5393,Z811,Z811⟩,⟨(R u4 Z1834 4),Z6418,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7747 u64 64),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4291,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1202 32),Z5571,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2210 u47 47),(R (R Z6790 u47 47) u70 70),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z478 78),Z4636,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1387,Z5828,Z1387,Z1387⟩,⟨(R u102 Z2376 102),(R Z7094 u64 64),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3331⟩,⟨⟨(R u78 Z684 78),(R (R Z5016 u15 15) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1609 32),Z6186,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2607 u118 118),Z7461,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3589⟩,⟨⟨(R u86 Z901 86),Z5427,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6490 u64 64),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2820 53),(R Z7793 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4059 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),Z5476,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u104 Z2010 104),Z6594,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z2903⟩,⟨⟨Z281,(R Z4384 u106 106),Z281,Z281⟩,⟨(R u121 Z1280 121),Z5731,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,(R (R Z6860 u47 47) u70 70),Z2238,Z2238⟩,(R u124 Z3089 124)⟩,⟨⟨(R u4 Z551 4),Z4718,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1441 u96 96),(R Z5984 u70 70),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2444,Z7191,Z2444,Z2444⟩,Z3412⟩,⟨⟨Z740,(R Z5053 u15 15),Z740,Z740⟩,⟨Z1712,Z6298,Z1712,Z1712⟩,⟨Z2672,(R (R Z7631 u47 47) u64 64),Z2672,Z2672⟩,Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4089 u15 15),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),Z5505,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6688 u64 64),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z351 4),Z4524,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1322,(R Z5764 u106 106),Z1322,Z1322⟩,⟨(R u124 Z2287 124),(R Z6931 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z589 68),(R Z4957 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1499 u85 85),Z6050,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2480 u40 40) u64 64),Z7358,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3447⟩,⟨⟨Z756,Z5366,Z756,Z756⟩,⟨Z1805,Z6362,Z1805,Z1805⟩,⟨(R u124 Z2710 124),Z7701,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4118 u15 15),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1163 87),Z5552,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2147,(R Z6740 u70 70),Z2147,Z2147⟩,(R u62 (R u57 Z2951 57) 62)⟩,⟨⟨(R u65 Z427 65),Z4590,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1362,Z5797,Z1362,Z1362⟩,⟨Z2336,(R Z7021 u64 64),Z2336,Z2336⟩,Z3247⟩,⟨⟨(R u78 Z633 78),(R (R Z5002 u15 15) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1591,Z6126,Z1591,Z1591⟩,⟨Z2503,(R Z7431 u47 47),Z2503,Z2503⟩,Z3506⟩,⟨⟨(R u65 Z851 65),Z5402,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),(R Z6438 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),Z7759,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4310,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 (R u86 Z1212 86) 87),Z5577,(R u87 (R u86 Z1212 86) 87),(R u87 (R u86 Z1212 86) 87)⟩,⟨(R Z2215 u47 47),(R (R Z6815 u47 47) u70 70),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R Z515 u15 15),Z4648,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1391,Z5842,Z1391,Z1391⟩,⟨Z2428,Z7128,Z2428,Z2428⟩,Z3351⟩,⟨⟨(R u78 Z691 78),(R Z5022 u15 15),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1617 32),Z6202,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2623,Z7484,Z2623,Z2623⟩,Z3595⟩,⟨⟨Z914,Z5456,Z914,Z914⟩,⟨(R u117 Z1911 117),Z6502,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7814 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z941,Z5463,Z941,Z941⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6530 u64 64),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7832 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u1 Z182 1),Z4338,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u57 Z1239 57),(R Z5710 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2221,(R (R Z6828 u64 64) u70 70),Z2221,Z2221⟩,(R u121 Z3037 121)⟩,⟨⟨Z531,Z4674,Z531,Z531⟩,⟨(R u32 Z1400 32),Z5856,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2433,Z7137,Z2433,Z2433⟩,Z3359⟩,⟨⟨(R u78 Z701 78),(R Z5031 u15 15),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z6232 u64 64),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2649,(R Z7530 u64 64),Z2649,Z2649⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4066 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),Z5483,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2029,(R Z6618 u47 47),Z2029,Z2029⟩,(R u57 Z2916 57)⟩,⟨⟨(R u87 Z321 87),Z4396,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1300,Z5742,Z1300,Z1300⟩,⟨Z2243,(R (R Z6875 u47 47) u70 70),Z2243,Z2243⟩,(R u124 Z3094 124)⟩,⟨⟨(R u4 Z561 4),(R Z4941 u15 15),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1461,(R Z6002 u70 70),Z1461,Z1461⟩,⟨Z2449,Z7253,Z2449,Z2449⟩,Z3420⟩,⟨⟨Z745,Z5329,Z745,Z745⟩,⟨Z1736,Z6318,Z1736,Z1736⟩,⟨Z2693,Z7656,Z2693,Z2693⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4095 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),Z5537,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2091 57),(R (R Z6705 u47 47) u64 64),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4552,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1330,(R Z5773 u106 106),Z1330,Z1330⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z6943 u47 47),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z618,(R Z4962 u15 15),Z618,Z618⟩,⟨(R u62 (R u32 Z1513 32) 62),Z6074,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u104 Z2488 104),(R (R Z7396 u47 47) u64 64),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3488⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5376 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1816,Z6394,Z1816,Z1816⟩,⟨(R u53 Z2725 53),(R Z7730 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4260,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 (R Z1176 u85 85) 87),Z5559,(R u87 (R Z1176 u85 85) 87),(R u87 (R Z1176 u85 85) 87)⟩,⟨Z2157,(R (R Z6778 u64 64) u70 70),Z2157,Z2157⟩,(R u57 Z2956 57)⟩,⟨⟨Z440,Z4606,Z440,Z440⟩,⟨Z1370,Z5813,Z1370,Z1370⟩,⟨Z2346,Z7038,Z2346,Z2346⟩,Z3263⟩,⟨⟨Z639,(R Z5007 u15 15),Z639,Z639⟩,⟨(R u87 Z1596 87),(R Z6158 u47 47),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7442,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3563⟩,⟨⟨(R Z887 u22 22),Z5420,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6454,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z7767 u47 47) u64 64),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z952,(R Z5467 u106 106),Z952,Z952⟩,⟨(R (R Z1998 u40 40) u47 47),Z6550,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R Z2881 u64 64),(R (R Z7850 u47 47) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z214 65),Z4352,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),Z5718,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2228,(R (R Z6838 u64 64) u70 70),Z2228,Z2228⟩,(R u121 Z3041 121)⟩,⟨⟨Z540,Z4691,Z540,Z540⟩,⟨Z1422,(R Z5958 u70 70),Z1422,Z1422⟩,⟨Z2437,(R Z7151 u64 64),Z2437,Z2437⟩,Z3376⟩,⟨⟨Z733,(R Z5037 u15 15),Z733,Z733⟩,⟨(R u1 Z1663 1),Z6254,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,(R Z7577 u64 64),Z2661,Z2661⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4080 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),Z5490,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 Z2061 104),Z6634,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u57 Z2921 57)⟩,⟨⟨Z329,Z4404,Z329,Z329⟩,⟨Z1311,(R Z5753 u106 106),Z1311,Z1311⟩,⟨(R Z2266 u60 60),(R (R Z6880 u64 64) u70 70),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u68 Z574 68),(R Z4945 u15 15),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1471 u61 61),(R Z6022 u70 70),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2453,(R Z7277 u64 64),Z2453,Z2453⟩,Z3427⟩,⟨⟨Z749,Z5333,Z749,Z749⟩,⟨Z1765,(R Z6338 u47 47),Z1765,Z1765⟩,⟨(R u124 Z2700 124),(R Z7681 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4102 u15 15),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R u86 (R Z1124 u85 85) 86) u118 118),(R Z5543 u106 106),(R (R u86 (R Z1124 u85 85) 86) u118 118),(R (R u86 (R Z1124 u85 85) 86) u118 118)⟩,⟨(R u121 Z2121 121),(R Z6716 u70 70),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z392 1),(R Z4564 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,(R Z5779 u106 106),Z1338,Z1338⟩,⟨Z2323,(R Z6981 u64 64),Z2323,Z2323⟩,Z3211⟩,⟨⟨(R Z624 u14 14),(R Z4970 u15 15),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z6094,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2493,Z7415,Z2493,Z2493⟩,Z3495⟩,⟨⟨(R u78 Z797 78),Z5389,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1827 4),Z6406,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),(R Z7740 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4282,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 (R Z1181 u85 85) 87),Z5565,(R u87 (R Z1181 u85 85) 87),(R u87 (R Z1181 u85 85) 87)⟩,⟨Z2193,(R Z6785 u70 70),Z2193,Z2193⟩,Z2999⟩,⟨⟨(R Z466 u14 14),Z4626,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1375,Z5822,Z1375,Z1375⟩,⟨(R u62 Z2351 62),Z7070,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R (R Z3314 u96 96) u126 126)⟩,⟨⟨(R u78 Z679 78),(R (R Z5013 u15 15) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1602 u96 96),Z6174,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2581,(R Z7452 u64 64),Z2581,Z2581⟩,Z3574⟩,⟨⟨(R u86 Z895 86),Z5424,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u53 Z1885 53),Z6474,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2809 53),(R Z7781 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3938,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z961 87),Z5473,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u104 Z2005 104),(R Z6566 u64 64),(R u104 Z2005 104),(R u104 Z2005 104)⟩,Z2894⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4378,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u121 Z1276 121),Z5725,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2235,(R Z6844 u70 70),Z2235,Z2235⟩,(R u124 Z3086 124)⟩,⟨⟨Z545,Z4706,Z545,Z545⟩,⟨(R u124 Z1430 124),(R Z5974 u70 70),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2441,(R (R Z7171 u47 47) u64 64),Z2441,Z2441⟩,Z3384⟩,⟨⟨Z737,(R Z5046 u15 15),Z737,Z737⟩,⟨(R u65 Z1700 65),(R Z6290 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,(R Z7617 u64 64),Z2667,Z2667⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4084 u15 15) u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),Z5498,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z6678 u47 47),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z340 4),Z4420,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1317,(R Z5761 u106 106),Z1317,Z1317⟩,⟨(R u124 Z2276 124),Z6902,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u68 Z583 68),(R Z4952 u15 15),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1495 u85 85),Z6034,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2477 u47 47) u64 64),Z7295,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3443⟩,⟨⟨Z753,Z5339,Z753,Z753⟩,⟨Z1794,Z6350,Z1794,Z1794⟩,⟨(R u124 Z2706 124),(R Z7687 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4107 u15 15),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1160 87),(R Z5547 u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u121 Z2128 121),(R Z6727 u70 70),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z421 65),(R Z4574 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1347,Z5791,Z1347,Z1347⟩,⟨Z2330,(R Z7000 u64 64),Z2330,Z2330⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u78 Z629 78),(R Z4974 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1560 32),Z6114,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u104 Z2498 104),Z7426,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3501⟩,⟨⟨(R u1 Z814 1),Z5396,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),Z6422,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),Z7750,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4292,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1205 u22 22) u23 23),Z5572,(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨(R Z2211 u47 47),(R (R Z6792 u64 64) u70 70),(R Z2211 u47 47),(R Z2211 u47 47)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z490 u106 106),Z4645,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1388,Z5831,Z1388,Z1388⟩,⟨(R u78 Z2378 78),Z7107,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3337⟩,⟨⟨(R u78 Z685 78),(R (R Z5017 u15 15) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1611 32),Z6190,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2608 u118 118),Z7466,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3591⟩,⟨⟨(R u86 Z903 86),Z5430,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6492 u64 64),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2833 117),(R Z7796 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4061 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),Z5477,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u104 Z2012 104),(R Z6600 u64 64),(R u104 Z2012 104),(R u104 Z2012 104)⟩,(R u104 Z2904 104)⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4388,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1282,Z5733,Z1282,Z1282⟩,⟨Z2239,(R (R Z6862 u64 64) u70 70),Z2239,Z2239⟩,(R u124 Z3090 124)⟩,⟨⟨(R u4 Z554 4),Z4719,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,(R Z5986 u70 70),Z1447,Z1447⟩,⟨Z2445,Z7194,Z2445,Z2445⟩,Z3413⟩,⟨⟨Z741,Z5320,Z741,Z741⟩,⟨Z1720,Z6302,Z1720,Z1720⟩,⟨Z2673,Z7639,Z2673,Z2673⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4090 u15 15),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5532 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 Z2081 104),Z6694,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z365 68),Z4528,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1325,(R Z5767 u106 106),Z1325,Z1325⟩,⟨(R Z2290 u106 106),Z6933,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z590 68),(R Z4958 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,Z6054,Z1500,Z1500⟩,⟨(R u104 Z2482 104),(R Z7361 u64 64),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3469⟩,⟨⟨Z757,Z5372,Z757,Z757⟩,⟨Z1808,Z6370,Z1808,Z1808⟩,⟨Z2715,(R Z7704 u64 64),Z2715,Z2715⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4119 u15 15),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1164 87),Z5553,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2149,(R (R Z6747 u64 64) u70 70),Z2149,Z2149⟩,(R u62 (R u57 Z2952 57) 62)⟩,⟨⟨(R u65 Z428 65),Z4592,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1363,Z5798,Z1363,Z1363⟩,⟨Z2339,(R Z7030 u64 64),Z2339,Z2339⟩,Z3258⟩,⟨⟨(R u78 Z634 78),(R Z5003 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1592,Z6130,Z1592,Z1592⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7433 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3546⟩,⟨⟨(R Z859 u85 85),Z5407,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u68 Z1854 68),Z6442,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),(R Z7760 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3823⟩⟩,⟨⟨⟨Z175,Z4311,Z175,Z175⟩,⟨(R u87 Z1218 87),Z5580,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2216,(R (R Z6817 u64 64) u70 70),Z2216,Z2216⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z517,Z4652,Z517,Z517⟩,⟨Z1392,Z5843,Z1392,Z1392⟩,⟨Z2429,Z7129,Z2429,Z2429⟩,Z3352⟩,⟨⟨(R u78 Z694 78),(R Z5024 u15 15),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1618 32),Z6206,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2632,(R Z7485 u64 64),Z2632,Z2632⟩,Z3596⟩,⟨⟨Z917,Z5457,Z917,Z917⟩,⟨(R u117 Z1913 117),Z6506,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2843 117),(R Z7817 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z942 u23 23),(R Z5464 u106 106),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6532 u64 64),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7845 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4340,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1242 57),(R Z5713 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,(R Z6831 u70 70),Z2222,Z2222⟩,(R u121 Z3038 121)⟩,⟨⟨Z532,Z4676,Z532,Z532⟩,⟨(R u32 Z1405 32),Z5859,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2434,Z7140,Z2434,Z2434⟩,Z3372⟩,⟨⟨(R u78 (R Z702 u70 70) 78),(R Z5032 u15 15),(R u78 (R Z702 u70 70) 78),(R u78 (R Z702 u70 70) 78)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6234,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2658,(R Z7538 u64 64),Z2658,Z2658⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4067 u15 15),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),Z5484,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6622,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,(R u57 Z2917 57)⟩,⟨⟨Z322,Z4398,Z322,Z322⟩,⟨Z1302,Z5743,Z1302,Z1302⟩,⟨Z2249,(R (R Z6877 u64 64) u70 70),Z2249,Z2249⟩,(R u124 Z3095 124)⟩,⟨⟨(R u4 Z563 4),(R (R Z4942 u15 15) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1464,(R Z6010 u70 70),Z1464,Z1464⟩,⟨Z2450,(R Z7254 u47 47),Z2450,Z2450⟩,Z3422⟩,⟨⟨Z746,(R Z5330 u106 106),Z746,Z746⟩,⟨(R u102 Z1744 102),Z6322,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u124 Z2694 124),(R Z7659 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4096 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),Z5538,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u57 Z2093 57),(R (R Z6706 u47 47) u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4556 u106 106),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1331,(R Z5774 u106 106),Z1331,Z1331⟩,⟨(R Z2320 u61 61),(R Z6945 u64 64),(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z619,(R Z4965 u15 15),Z619,Z619⟩,⟨(R u86 Z1531 86),Z6082,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u104 Z2489 104),(R Z7397 u64 64),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3489⟩,⟨⟨(R u78 Z785 78),(R Z5378 u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1817,(R Z6398 u64 64),Z1817,Z1817⟩,⟨(R u53 Z2726 53),(R (R Z7731 u47 47) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4270,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 (R Z1177 u85 85) 87),Z5560,(R u87 (R Z1177 u85 85) 87),(R u87 (R Z1177 u85 85) 87)⟩,⟨Z2159,(R Z6780 u70 70),Z2159,Z2159⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z456,Z4620,Z456,Z456⟩,⟨Z1372,Z5817,Z1372,Z1372⟩,⟨Z2347,Z7042,Z2347,Z2347⟩,(R u124 Z3295 124)⟩,⟨⟨Z640,(R Z5008 u15 15),Z640,Z640⟩,⟨(R u87 Z1597 87),Z6162,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7443 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3566⟩,⟨⟨Z888,(R Z5421 u106 106),Z888,Z888⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6458,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2806,(R Z7768 u64 64),Z2806,Z2806⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z954 87),(R Z5468 u106 106),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6556,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7851 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z219 65),Z4354,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1270 121),Z5720,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,(R Z6839 u70 70),Z2230,Z2230⟩,(R u124 Z3083 124)⟩,⟨⟨Z541,Z4692,Z541,Z541⟩,⟨Z1423,(R Z5962 u70 70),Z1423,Z1423⟩,⟨Z2438,(R Z7157 u64 64),Z2438,Z2438⟩,Z3378⟩,⟨⟨Z734,(R Z5038 u15 15),Z734,Z734⟩,⟨(R u65 Z1689 65),Z6262,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,Z7593,Z2663,Z2663⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4081 u15 15) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z5493,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 Z2064 104),(R Z6642 u47 47),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u57 Z2922 57)⟩,⟨⟨Z334,Z4406,Z334,Z334⟩,⟨Z1313,(R Z5754 u106 106),Z1313,Z1313⟩,⟨(R Z2267 u60 60),(R (R (R Z6882 u47 47) u64 64) u70 70),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u68 Z577 68),(R Z4947 u15 15),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1472 u61 61),(R (R Z6026 u64 64) u70 70),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2454,(R Z7289 u64 64),Z2454,Z2454⟩,Z3428⟩,⟨⟨Z750,Z5334,Z750,Z750⟩,⟨Z1782,Z6342,Z1782,Z1782⟩,⟨(R u124 Z2701 124),(R Z7682 u47 47),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4104 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R u86 (R (R Z1125 u70 70) u85 85) 86) u118 118),(R Z5544 u106 106),(R (R u86 (R (R Z1125 u70 70) u85 85) 86) u118 118),(R (R u86 (R (R Z1125 u70 70) u85 85) 86) u118 118)⟩,⟨(R u121 Z2123 121),(R Z6719 u70 70),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z398 1),(R Z4566 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1339,(R Z5782 u106 106),Z1339,Z1339⟩,⟨Z2325,(R Z6991 u64 64),Z2325,Z2325⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u78 Z626 78),(R Z4971 u15 15),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1553,(R Z6098 u64 64),Z1553,Z1553⟩,⟨(R u104 Z2494 104),Z7418,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3496⟩,⟨⟨(R u78 Z799 78),Z5390,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1828 4),Z6410,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),Z7743,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4284,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,Z5567,Z1182,Z1182⟩,⟨Z2198,(R Z6788 u70 70),Z2198,Z2198⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z467 78),Z4628,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1377,Z5824,Z1377,Z1377⟩,⟨(R u62 Z2354 62),Z7071,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3323⟩,⟨⟨(R u78 Z681 78),(R (R Z5014 u15 15) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1607 32),Z6178,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2582,Z7457,Z2582,Z2582⟩,Z3575⟩,⟨⟨(R u86 Z897 86),Z5425,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u53 Z1891 53),Z6478,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2817 53),Z7787,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3970,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,Z5474,Z967,Z967⟩,⟨(R u104 Z2007 104),(R Z6568 u64 64),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u104 Z2895 104)⟩,⟨⟨(R (R (R Z253 u14 14) u22 22) u38 38),Z4380,(R (R (R Z253 u14 14) u22 22) u38 38),(R (R (R Z253 u14 14) u22 22) u38 38)⟩,⟨(R u121 Z1277 121),Z5727,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2236,(R (R Z6847 u64 64) u70 70),Z2236,Z2236⟩,(R u124 Z3087 124)⟩,⟨⟨Z546,Z4708,Z546,Z546⟩,⟨(R u124 Z1435 124),(R Z5978 u70 70),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2442,(R Z7172 u64 64),Z2442,Z2442⟩,Z3385⟩,⟨⟨Z738,(R Z5047 u15 15),Z738,Z738⟩,⟨(R u65 Z1703 65),(R Z6292 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,(R Z7626 u64 64),Z2669,Z2669⟩,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4086 u15 15),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),Z5499,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6682,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨(R u4 Z345 4),(R Z4516 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1319,(R Z5762 u106 106),Z1319,Z1319⟩,⟨(R u124 Z2278 124),Z6904,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z3103 124)⟩,⟨⟨(R u68 Z586 68),(R Z4955 u15 15),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1497 u85 85),Z6042,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),(R Z7306 u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,Z3445⟩,⟨⟨Z754,(R Z5363 u106 106),Z754,Z754⟩,⟨Z1796,Z6354,Z1796,Z1796⟩,⟨(R u124 Z2707 124),Z7693,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4108 u15 15),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1161 87),(R Z5550 u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2131 u106 106),(R (R Z6728 u47 47) u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z422 65),(R Z4586 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,Z5792,Z1349,Z1349⟩,⟨Z2332,(R Z7008 u64 64),Z2332,Z2332⟩,Z3245⟩,⟨⟨(R u78 Z631 78),(R Z4975 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1566,Z6118,Z1566,Z1566⟩,⟨Z2499,Z7427,Z2499,Z2499⟩,Z3503⟩,⟨⟨(R u65 Z840 65),Z5398,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),Z6430,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),(R Z7751 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4294,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 (R u86 Z1209 86) 87),Z5573,(R u87 (R u86 Z1209 86) 87),(R u87 (R u86 Z1209 86) 87)⟩,⟨(R Z2212 u47 47),(R Z6808 u70 70),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 Z3014 57)⟩,⟨⟨Z493,Z4646,Z493,Z493⟩,⟨Z1389,Z5834,Z1389,Z1389⟩,⟨(R u102 (R u78 Z2383 78) 102),(R Z7117 u64 64),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,Z3339⟩,⟨⟨(R u78 Z688 78),(R (R Z5020 u15 15) u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1612 32),Z6194,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2611 u118 118),Z7472,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3593⟩,⟨⟨Z905,(R Z5454 u106 106),Z905,Z905⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6494,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2834 117),(R Z7802 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4062 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),Z5480,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 Z2013 104),Z6602,(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u104 Z2905 104)⟩,⟨⟨(R Z303 u15 15),Z4390,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1288,Z5734,Z1288,Z1288⟩,⟨Z2240,(R Z6865 u70 70),Z2240,Z2240⟩,(R u124 Z3091 124)⟩,⟨⟨(R u4 Z555 4),Z4720,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1450,(R Z5990 u70 70),Z1450,Z1450⟩,⟨Z2446,Z7197,Z2446,Z2446⟩,Z3415⟩,⟨⟨Z742,Z5321,Z742,Z742⟩,⟨Z1726,Z6306,Z1726,Z1726⟩,⟨Z2678,(R Z7642 u64 64),Z2678,Z2678⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4092 u15 15),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z5533,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2083,(R Z6697 u64 64),Z2083,Z2083⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z366 68),Z4538,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1326,(R Z5768 u106 106),Z1326,Z1326⟩,⟨Z2295,Z6934,Z2295,Z2295⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z592 68),(R Z4959 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1501 32),Z6058,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u104 Z2485 104),(R Z7369 u64 64),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3470⟩,⟨⟨Z758,(R Z5373 u106 106),Z758,Z758⟩,⟨Z1813,Z6374,Z1813,Z1813⟩,⟨(R u53 Z2721 53),(R Z7717 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4120 u15 15),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1165 87),Z5554,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2151,(R Z6749 u70 70),Z2151,Z2151⟩,(R u62 (R u57 Z2953 57) 62)⟩,⟨⟨(R u65 Z430 65),Z4596,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1364,Z5801,Z1364,Z1364⟩,⟨Z2342,(R Z7033 u64 64),Z2342,Z2342⟩,Z3259⟩,⟨⟨(R u78 Z635 78),(R Z5004 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u87 Z1593 87),Z6138,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7436,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3547⟩,⟨⟨Z864,Z5408,Z864,Z864⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z6446 u64 64),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R (R u117 (R Z2752 u85 85) 117) u118 118),(R Z7762 u64 64),(R (R u117 (R Z2752 u85 85) 117) u118 118),(R (R u117 (R Z2752 u85 85) 117) u118 118)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4312,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1221 86),Z5583,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2217,(R Z6821 u70 70),Z2217,Z2217⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z525,Z4656,Z525,Z525⟩,⟨Z1393,Z5846,Z1393,Z1393⟩,⟨Z2430,Z7132,Z2430,Z2430⟩,Z3353⟩,⟨⟨(R u78 Z697 78),(R Z5025 u15 15),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1620 32),(R Z6222 u47 47),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2634,(R (R Z7487 u47 47) u64 64),Z2634,Z2634⟩,Z3613⟩,⟨⟨Z926,Z5458,Z926,Z926⟩,⟨(R u117 Z1914 117),Z6518,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2844 117),(R Z7826 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u87 Z948 87),(R Z5465 u106 106),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z6534,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨Z2859,(R (R Z7847 u47 47) u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z193 1),Z4346,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u57 Z1248 57),(R Z5716 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,(R Z6834 u70 70),Z2223,Z2223⟩,(R u121 Z3039 121)⟩,⟨⟨Z535,Z4678,Z535,Z535⟩,⟨(R u32 Z1406 32),Z5865,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2435,Z7141,Z2435,Z2435⟩,Z3373⟩,⟨⟨(R u78 (R Z703 u70 70) 78),(R Z5035 u15 15),(R u78 (R Z703 u70 70) 78),(R u78 (R Z703 u70 70) 78)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6246,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2659,(R Z7551 u64 64),Z2659,Z2659⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4068 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),Z5487,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6626 u64 64),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u87 Z323 87),Z4400,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1305,Z5746,Z1305,Z1305⟩,⟨Z2255,(R (R Z6878 u47 47) u70 70),Z2255,Z2255⟩,(R u124 Z3096 124)⟩,⟨⟨(R u4 Z564 4),(R Z4943 u15 15),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1469 u61 61),(R Z6014 u70 70),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2451,(R Z7256 u64 64),Z2451,Z2451⟩,Z3424⟩,⟨⟨Z747,Z5331,Z747,Z747⟩,⟨(R u102 Z1750 102),Z6330,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u124 Z2697 124),(R Z7666 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4098 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1113 86),Z5541,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u57 Z2095 57),(R (R Z6708 u47 47) u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2938 121)⟩,⟨⟨Z387,(R Z4560 u106 106),Z387,Z387⟩,⟨Z1336,(R Z5775 u106 106),Z1336,Z1336⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6958 u64 64),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4968 u15 15),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u78 Z1532 78),Z6086,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2490,Z7399,Z2490,Z2490⟩,Z3491⟩,⟨⟨(R u78 Z786 78),(R Z5381 u106 106),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1818,(R Z6400 u64 64),Z1818,Z1818⟩,⟨(R u53 Z2728 53),Z7736,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4274 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 (R Z1178 u85 85) 87),Z5561,(R u87 (R Z1178 u85 85) 87),(R u87 (R Z1178 u85 85) 87)⟩,⟨Z2161,(R Z6781 u70 70),Z2161,Z2161⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R Z461 u14 14),Z4622,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1373,Z5818,Z1373,Z1373⟩,⟨Z2348,(R Z7052 u64 64),Z2348,Z2348⟩,(R u124 Z3296 124)⟩,⟨⟨Z641,(R Z5011 u15 15),Z641,Z641⟩,⟨Z1598,(R Z6166 u64 64),Z1598,Z1598⟩,⟨Z2560,Z7449,Z2560,Z2560⟩,Z3568⟩,⟨⟨(R Z890 u22 22),Z5422,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u68 Z1864 68),Z6462,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2807 53),Z7771,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z956 87),(R Z5469 u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z2003 u47 47),(R Z6558 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R (R Z2885 u40 40) u64 64),(R (R Z7852 u47 47) u64 64),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z225 u70 70) u85 85),Z4366,(R (R Z225 u70 70) u85 85),(R (R Z225 u70 70) u85 85)⟩,⟨(R u121 Z1271 121),Z5721,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,(R Z6840 u70 70),Z2233,Z2233⟩,(R u124 Z3084 124)⟩,⟨⟨Z543,Z4694,Z543,Z543⟩,⟨(R u124 Z1424 124),(R Z5966 u70 70),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2439,(R Z7166 u64 64),Z2439,Z2439⟩,Z3380⟩,⟨⟨Z735,(R Z5041 u15 15),Z735,Z735⟩,⟨(R u65 Z1694 65),(R Z6282 u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R Z7596 u64 64),Z2665,Z2665⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4082 u15 15) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),Z5494,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u104 Z2065 104),Z6646,(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z335 4),Z4408,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1315,(R Z5757 u106 106),Z1315,Z1315⟩,⟨(R Z2268 u60 60),(R (R Z6883 u64 64) u70 70),(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u68 Z580 68),(R Z4948 u15 15),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1476,(R (R Z6028 u64 64) u70 70),Z1476,Z1476⟩,⟨Z2467,(R (R Z7291 u47 47) u64 64),Z2467,Z2467⟩,Z3430⟩,⟨⟨Z751,Z5335,Z751,Z751⟩,⟨Z1787,(R Z6346 u64 64),Z1787,Z1787⟩,⟨(R u124 Z2703 124),(R Z7684 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4105 u15 15),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R u86 (R (R Z1126 u70 70) u85 85) 86) u118 118),(R Z5545 u106 106),(R (R u86 (R (R Z1126 u70 70) u85 85) 86) u118 118),(R (R u86 (R (R Z1126 u70 70) u85 85) 86) u118 118)⟩,⟨(R u121 Z2125 121),(R Z6720 u70 70),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z415 65),(R Z4567 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,(R Z5785 u106 106),Z1341,Z1341⟩,⟨Z2326,Z6992,Z2326,Z2326⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u78 Z627 78),(R Z4972 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1554 32),(R Z6100 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u104 Z2495 104),Z7421,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3498⟩,⟨⟨(R Z809 u96 96),Z5392,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u4 Z1833 4),Z6414,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),Z7744,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4290,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1200 32),Z5568,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2204,(R Z6789 u70 70),Z2204,Z2204⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z472 78),Z4634,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1381,Z5827,Z1381,Z1381⟩,⟨(R u62 Z2360 62),(R Z7081 u64 64),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3325⟩,⟨⟨(R u78 Z682 78),(R (R Z5015 u15 15) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1608 32),Z6182,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2602,(R Z7460 u64 64),Z2602,Z2602⟩,Z3581⟩,⟨⟨Z899,Z5426,Z899,Z899⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6486,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u53 Z2818 53),(R Z7791 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4057 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z5475,Z970,Z970⟩,⟨(R u104 Z2008 104),Z6570,(R u104 Z2008 104),(R u104 Z2008 104)⟩,(R u104 Z2902 104)⟩,⟨⟨(R (R (R Z254 u14 14) u22 22) u38 38),(R Z4382 u106 106),(R (R (R Z254 u14 14) u22 22) u38 38),(R (R (R Z254 u14 14) u22 22) u38 38)⟩,⟨(R u121 Z1279 121),Z5728,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,(R (R Z6855 u64 64) u70 70),Z2237,Z2237⟩,(R u124 Z3088 124)⟩,⟨⟨(R u4 Z548 4),Z4717,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1436 124),(R Z5982 u70 70),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2443,(R Z7187 u64 64),Z2443,Z2443⟩,Z3386⟩,⟨⟨Z739,(R Z5050 u15 15),Z739,Z739⟩,⟨Z1706,Z6294,Z1706,Z1706⟩,⟨Z2670,(R Z7629 u64 64),Z2670,Z2670⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4088 u15 15),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),Z5502,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6686 u64 64),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z346 4),Z4520,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1320,(R Z5763 u106 106),Z1320,Z1320⟩,⟨(R u124 Z2285 124),(R Z6916 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3104 124)⟩,⟨⟨(R u68 Z587 68),(R (R Z4956 u15 15) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1498 u85 85),Z6046,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),(R Z7342 u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,Z3446⟩,⟨⟨Z755,Z5365,Z755,Z755⟩,⟨Z1802,Z6358,Z1802,Z1802⟩,⟨(R u124 Z2709 124),(R Z7696 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4117 u15 15),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u87 Z1162 87),Z5551,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2145,(R (R Z6730 u64 64) u70 70),Z2145,Z2145⟩,Z2946⟩,⟨⟨(R u65 Z424 65),(R Z4588 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z5795,Z1358,Z1358⟩,⟨Z2334,(R Z7015 u64 64),Z2334,Z2334⟩,Z3246⟩,⟨⟨(R u78 Z632 78),(R Z4978 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u87 Z1590 87),Z6122,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u104 Z2500 104),Z7430,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3505⟩,⟨⟨(R u65 Z845 65),Z5399,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6436,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2744 117),(R Z7753 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4296,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 (R u86 Z1211 86) 87),Z5576,(R u87 (R u86 Z1211 86) 87),(R u87 (R u86 Z1211 86) 87)⟩,⟨(R Z2214 u47 47),(R Z6814 u70 70),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z514 u15 15),Z4647,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1390,Z5839,Z1390,Z1390⟩,⟨(R u102 (R u78 Z2389 78) 102),(R Z7127 u64 64),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,Z3341⟩,⟨⟨(R u78 Z690 78),(R Z5021 u15 15),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1614 32),Z6198,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2613,(R Z7483 u47 47),Z2613,Z2613⟩,Z3594⟩,⟨⟨(R u86 Z908 86),Z5455,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u117 Z1909 117),Z6498,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2835 117),(R Z7811 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4064 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),Z5481,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2014,Z6610,Z2014,Z2014⟩,(R Z2907 u118 118)⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z4392,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1296,Z5737,Z1296,Z1296⟩,⟨Z2241,(R (R Z6866 u47 47) u70 70),Z2241,Z2241⟩,(R u124 Z3092 124)⟩,⟨⟨(R u4 Z557 4),(R Z4937 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1458,(R Z5994 u70 70),Z1458,Z1458⟩,⟨Z2447,(R Z7201 u64 64),Z2447,Z2447⟩,Z3417⟩,⟨⟨Z743,Z5322,Z743,Z743⟩,⟨(R Z1734 u38 38),Z6310,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2691 u60 60),Z7648,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3684⟩⟩,⟨⟨⟨Z88,(R Z4093 u15 15),Z88,Z88⟩,⟨(R u68 Z1016 68),Z5534,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2086 57),(R Z6700 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4549,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1328,(R Z5769 u106 106),Z1328,Z1328⟩,⟨(R (R Z2316 u47 47) u61 61),Z6935,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,(R u62 Z3175 62)⟩,⟨⟨Z595,(R Z4960 u15 15),Z595,Z595⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6062,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2486,(R Z7382 u64 64),Z2486,Z2486⟩,Z3471⟩,⟨⟨(R u32 Z777 32),(R Z5374 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1814,Z6382,Z1814,Z1814⟩,⟨(R u53 Z2722 53),(R Z7727 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4254,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1172 87),Z5555,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2154,(R (R Z6763 u64 64) u70 70),Z2154,Z2154⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z431 65),Z4602,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1368,Z5806,Z1368,Z1368⟩,⟨Z2344,(R (R Z7035 u47 47) u64 64),Z2344,Z2344⟩,Z3260⟩,⟨⟨Z637,(R Z5005 u15 15),Z637,Z637⟩,⟨(R u87 Z1594 87),Z6150,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7439,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3548⟩,⟨⟨Z879,Z5411,Z879,Z879⟩,⟨(R u68 Z1859 68),(R Z6448 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),(R Z7763 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4316,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1224 86),(R Z5708 u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2219,(R Z6822 u70 70),Z2219,Z2219⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z526,Z4660,Z526,Z526⟩,⟨Z1394,Z5849,Z1394,Z1394⟩,⟨Z2431,Z7133,Z2431,Z2431⟩,Z3355⟩,⟨⟨(R u78 (R Z699 u70 70) 78),(R Z5028 u15 15),(R u78 (R Z699 u70 70) 78),(R u78 (R Z699 u70 70) 78)⟩,⟨(R u32 Z1623 32),Z6226,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2635,(R Z7511 u64 64),Z2635,Z2635⟩,Z3614⟩,⟨⟨(R Z938 u23 23),Z5459,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u117 Z1917 117),(R Z6522 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7829 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31204 ok31204)
