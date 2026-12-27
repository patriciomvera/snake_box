import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s25352 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138547391594540) (lf 90117) (lf 90117)) (node (lf 97318524477583) (lf 1116988373152940076) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419557713788950) (lf 15234875406) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147495) (lf 12751896596) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403029131) (lf 963882479503720524) (lf 10403029131) (lf 10403029131)) (node (lf 1116994424494424216) (lf 9150503890549486485550) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123710025179297) (lf 1130511269615927332) (lf 123710025179297) (lf 123710025179297)) (node (lf 3514795) (lf 7969822190140798730272) (lf 3514795) (lf 3514795))) (node (node (lf 83572884127876) (lf 1135024762768031830) (lf 83572884127876) (lf 83572884127876)) (node (lf 8486466157489772093574) (lf 7896134317226884448332) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8855486620552901755048) (lf 124809469689944) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375445) (lf 990910677894496316) (lf 3375445) (lf 3375445))) (node (node (lf 55528357437477) (lf 1135002771930857500) (lf 55528357437477) (lf 55528357437477)) (node (lf 12322920481182758551622) (lf 1144039658134208596) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040911023) (lf 10335928334) (lf 16040911023) (lf 16040911023)) (lf 3506557))) (node (node (node (lf 1335443) (lf 963865986829303854) (lf 1335443) (lf 1335443)) (node (lf 11215841098488869093392) (lf 963882476215304236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 124804905746454) (lf 1777753) (lf 1777753)) (node (lf 66528440164409) (lf 6936714444521079078934) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 5301985295) (lf 113258623828046) (lf 5301985295) (lf 5301985295)) (node (lf 68723570745373) (lf 9150611976940543574062) (lf 68723570745373) (lf 68723570745373)) (node (lf 1859747) (lf 1022418282294476848) (lf 1859747) (lf 1859747)) (node (lf 3522845) (lf 7305658340891777351716) (lf 3522845) (lf 3522845))) (node (node (lf 3825410069) (lf 1117018059967332359) (lf 3825410069) (lf 3825410069)) (node (lf 14027399365) (lf 8855401037858544992332) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 6051198665889813790732) (lf 1941731) (lf 1941731)) (node (lf 3473755) (lf 14899773508) (lf 3473755) (lf 3473755))) (node (node (lf 1035923583082487942) (lf 1026932871938015260) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8781650092016033906830) (lf 9150666042126304673878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057660081) (lf 12751847438) (lf 132507057660081) (lf 132507057660081)) (lf 2953019399))) (node (node (node (lf 319495) (lf 927840488345157684) (lf 319495) (lf 319495)) (node (lf 33538661720085) (lf 1026938369496236076) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117012018962432152) (lf 124807187480636) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2089211) (lf 846764701211131936) (lf 2089211) (lf 2089211))) (node (node (lf 3288604689) (lf 1144027564110495822) (lf 3288604689) (lf 3288604689)) (node (lf 104466222612640) (lf 927840484922605620) (lf 104466222612640) (lf 104466222612640)) (node (lf 108203214782563847118798918) (lf 1022435875017654328) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375413) (lf 12752027684) (lf 3375413) (lf 3375413))) (node (node (lf 10403070090) (lf 1144046255204073477) (lf 10403070090) (lf 10403070090)) (node (lf 927853687049044106) (lf 9372062994310682837068) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389533805) (lf 7674566187574735667212) (lf 8389533805) (lf 8389533805)) (node (lf 3457383) (lf 1818844) (lf 3457383) (lf 3457383))) (node (node (lf 15637749927) (lf 126450682986524) (lf 15637749927) (lf 15637749927)) (node (lf 132505178595473) (lf 9298240003512342544486) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007267) (lf 792718206745051156) (lf 2007267) (lf 2007267)) (lf 125353386082332))) (node (node (node (lf 1384583) (lf 1116991672560844852) (lf 1384583) (lf 1384583)) (node (lf 3825524759) (lf 1117024657037197356) (lf 3825524759) (lf 3825524759)) (node (lf 140202833862871) (lf 124807321747488) (lf 140202833862871) (lf 140202833862871)) (node (lf 210015244697710) (lf 1044938477978583100) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10134659219) (lf 138546787287045) (lf 10134659219) (lf 10134659219)) (node (lf 8412634141899923931268) (lf 9371954894725486215220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 1859774) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 1044939578966605872) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 125351036813340) (lf 1318945) (lf 1318945)) (node (lf 121510062301381) (lf 1026938369496236116) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211047) (lf 1044939576550686732) (lf 7584211047) (lf 7584211047)) (lf 3391859)) (node (node (lf 33538124849165) (lf 1144039658134208540) (lf 33538124849165) (lf 33538124849165)) (node (lf 680003) (lf 1022425976460066828) (lf 680003) (lf 680003)) (node (lf 8121131093) (lf 990882087907393556) (lf 8121131093) (lf 8121131093)) (lf 112155286667269)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646432804871) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015105904807) (lf 927840484519739436) (lf 105015105904807) (lf 105015105904807)) (node (lf 119311441748167) (lf 1022408384810631188) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 999913476418306068) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476787339) (lf 1035940073541779532) (lf 11476787339) (lf 11476787339)) (node (lf 21072674858) (lf 7896134300734210031662) (lf 21072674858) (lf 21072674858)) (node (lf 123709890896033) (lf 16845668388) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227913) (lf 882809991307231264) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 1144031962157006934) (lf 1237015) (lf 1237015)) (node (lf 5436416071) (lf 9150512914241415659596) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 1859804) (lf 909421) (lf 909421)) (node (lf 3490133) (lf 122058945577028) (lf 3490133) (lf 3490133))) (node (node (lf 125906229436579) (lf 98961684070428) (lf 125906229436579) (lf 125906229436579)) (node (lf 122609573945547) (lf 1144040757645852756) (lf 122609573945547) (lf 122609573945547)) (node (lf 1974385) (lf 855774098683625486) (lf 1974385) (lf 1974385)) (lf 3408255))) (node (node (node (lf 1089541) (lf 1080959575597105157) (lf 1089541) (lf 1089541)) (node (lf 11879702673) (lf 1117004865827602476) (lf 11879702673) (lf 11879702673)) (node (lf 66526963769429) (lf 1022413882503069718) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164280) (lf 101165136543766) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 927820697673220230) (lf 1008919575154917454) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 17047216302) (lf 9150666020136072118318) (lf 17047216302) (lf 17047216302)) (node (lf 107598678076773038304280612) (lf 1022424879364341808) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244321) (lf 990888686051000356) (lf 3244321) (lf 3244321))) (node (node (lf 5973155865) (lf 1144039658134208517) (lf 5973155865) (lf 5973155865)) (node (lf 15638077641) (lf 8412724216084984234060) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 81373255860236) (lf 1958115) (lf 1958115)) (node (lf 3375457) (lf 999917877820325958) (lf 3375457) (lf 3375457))) (node (node (lf 3288670247) (lf 1144026463994478620) (lf 3288670247) (lf 3288670247)) (node (lf 53331750412361) (lf 9372081014206750490710) (lf 53331750412361) (lf 53331750412361)) (node (lf 1085498367919390896) (lf 108861181181966) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 98964972404764))) (node (node (node (lf 1368199) (lf 963869285229969460) (lf 1368199) (lf 1368199)) (node (lf 11363716797751741415444) (lf 1144031961552699436) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2834514) (lf 124809066528856) (lf 2834514) (lf 2834514)) (node (lf 208915598835772) (lf 120957017735200) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 10805715087) (lf 123154362794068) (lf 10805715087) (lf 10805715087)) (node (lf 4765294659) (lf 963869282075836468) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 15235219512) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522869) (lf 8560081975002093977638) (lf 3522869) (lf 3522869))) (node (node (lf 10403070090) (lf 1144050653720461432) (lf 10403070090) (lf 10403070090)) (node (lf 44535388872717) (lf 1035941170838667342) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 90169349013516) (lf 7315693645) (lf 7315693645)) (lf 3342697)) (node (node (lf 12416589993) (lf 139646433132572) (lf 12416589993) (lf 12416589993)) (node (lf 132506252353737) (lf 9372081023002843512934) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023651) (lf 972862191840198676) (lf 2023651) (lf 2023651)) (lf 136348368306204))) (node (node (node (lf 1384581) (lf 1135006071204577332) (lf 1384581) (lf 1384581)) (node (lf 1515577) (lf 7600869301964008489006) (lf 1515577) (lf 1515577)) (node (lf 123160269340878) (lf 1022435873407041568) (lf 123160269340878) (lf 123160269340878)) (node (lf 210015244697710) (lf 122059750588496) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10403111059) (lf 139646903238740) (lf 10403111059) (lf 10403111059)) (node (lf 1630279) (lf 9298185932829023305780) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 1022431477910601798) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162439) (lf 108863462883376) (lf 3162439) (lf 3162439))) (node (node (lf 10625756950164750401552) (lf 138546786959388) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 121509793800333) (lf 1135024762163740756) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 118756651761676) (lf 8523735143) (lf 8523735143)) (lf 3539315)) (node (node (lf 90673421238057828838834188) (lf 1144040757645852700) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 46734814781461) (lf 1044959917515800588) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566517) (lf 7305658332095684329492) (lf 8389566517) (lf 8389566517)) (lf 5637505029)))) (node (node (node (node (lf 1597573) (lf 918829990421299246) (lf 1597573) (lf 1597573)) (node (lf 8781505959783715651750) (lf 1026919677798285356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441649815) (lf 104463537561620) (lf 119311441649815) (lf 119311441649815)) (node (lf 974935) (lf 14899380244) (lf 974935) (lf 974935))) (node (node (lf 42334217805837) (lf 1117004866700378188) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094074909) (lf 1008901980485746734) (lf 4094074909) (lf 4094074909)) (node (lf 1013431976714698912) (lf 1022425978204897318) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195149) (lf 114359947362336) (lf 3195149) (lf 3195149))) (node (node (lf 117657945956486) (lf 1135030260326170720) (lf 117657945956486) (lf 117657945956486)) (node (lf 7047028805) (lf 1035940071327039564) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 15571116136) (lf 909411) (lf 909411)) (node (lf 3490135) (lf 15570813032) (lf 3490135) (lf 3490135))) (node (node (lf 1026919682161262724) (lf 1080962874132037660) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 122609439695047) (lf 1135043453861691476) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129454063665) (lf 7674593210272011567118) (lf 62129454063665) (lf 62129454063665)) (lf 3539327))) (node (node (node (lf 565253) (lf 1135002771930857477) (lf 565253) (lf 565253)) (node (lf 16174686353) (lf 1026933971449659436) (lf 16174686353) (lf 16174686353)) (node (lf 103972048137830297449857048) (lf 124809334931478) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136904835801273) (lf 8560181045397803286550) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1187857) (lf 1080977167783411717) (lf 1187857) (lf 1187857)) (node (lf 12819308721) (lf 7600977391653600460852) (lf 12819308721) (lf 12819308721)) (node (lf 134705543946405) (lf 1022435874480783408) (lf 134705543946405) (lf 134705543946405)) (node (lf 3440941) (lf 855787294299750436) (lf 3440941) (lf 3440941))) (node (node (lf 14563877015) (lf 1117019160351539302) (lf 14563877015) (lf 14563877015)) (node (lf 647243) (lf 8486529206778466173004) (lf 647243) (lf 647243)) (node (lf 1859787) (lf 828747003227209740) (lf 1859787) (lf 1859787)) (node (lf 3391845) (lf 8560262142076933308496) (lf 3391845) (lf 3391845))) (node (node (lf 3825541157) (lf 1035941170838618140) (lf 3825541157) (lf 3825541157)) (node (lf 101553901283135817486237712) (lf 9372026976508780085344) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958563) (lf 1044957168870948878) (lf 958563) (lf 958563)) (lf 113254932381701))) (node (node (node (lf 335877) (lf 1026919680013271092) (lf 335877) (lf 335877)) (node (lf 101716973625493) (lf 1035953265466703916) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103322218701) (lf 127558583795816) (lf 139103322218701) (lf 139103322218701)) (node (lf 139104664395965) (lf 11007115300) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11879456909) (lf 126450682986501) (lf 11879456909) (lf 11879456909)) (node (lf 14161600707) (lf 1080962874132299828) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 1022425979681292348) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522871) (lf 882809991709884454) (lf 3522871) (lf 3522871))) (node (node (lf 33537050976269) (lf 1144052852877934716) (lf 33537050976269) (lf 33537050976269)) (node (lf 100344827885064449117683724) (lf 1144027563506171982) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315497005) (lf 7674638245168773726220) (lf 7315497005) (lf 7315497005)) (lf 3506539)) (node (node (lf 3154485291) (lf 1117010363385823260) (lf 3154485291) (lf 3154485291)) (node (lf 8855378520966094717072) (lf 1022395190134030348) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056403) (lf 10335977492) (lf 2056403) (lf 2056403)) (lf 138547525812252))) (node (node (node (lf 1646737) (lf 1144013270459334708) (lf 1646737) (lf 1646737)) (node (lf 8120639513) (lf 8855247898978539700270) (lf 8120639513) (lf 8120639513)) (node (lf 139652943757518) (lf 16845635616) (lf 139652943757518) (lf 139652943757518)) (node (lf 1148555360443678910) (lf 1802394) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1220629) (lf 1026938371710943318) (lf 1220629) (lf 1220629)) (node (lf 127007486189767) (lf 9298194940028278063156) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803301) (lf 16845946950) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440973) (lf 990895284463042616) (lf 3440973) (lf 3440973))) (node (node (lf 2617548835) (lf 927837185984806940) (lf 2617548835) (lf 2617548835)) (node (lf 8117504253868195217548) (lf 1080987063388209236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 7674512145478718750734) (lf 8523735087) (lf 8523735087)) (lf 3449251)) (node (node (lf 26941189316623) (lf 1144052852273938460) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308436063486623764) (lf 124804905680910) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980582645) (lf 96766955749396) (lf 16980582645) (lf 16980582645)) (lf 125353251864620)))) (node (node (node (node (lf 1597575) (lf 95666437783598) (lf 1597575) (lf 1597575)) (node (lf 8781505959233624260750) (lf 1135006070465789996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 1022435872601735188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783975) (lf 120956615049238) (lf 17114783975) (lf 17114783975))) (node (node (lf 918813498284261508) (lf 1144026464464650316) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8389107741) (lf 1135002771931168814) (lf 8389107741) (lf 8389107741)) (node (lf 843875) (lf 138003608813606) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 14899478560) (lf 3227925) (lf 3227925))) (node (node (lf 2214797335) (lf 1080989262411497477) (lf 2214797335) (lf 2214797335)) (node (lf 13490512069) (lf 1144026463994544204) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 5903597691702104670220) (lf 811051) (lf 811051)) (node (lf 3342681) (lf 8560226106682844512324) (lf 3342681) (lf 3342681))) (node (node (lf 6912598055) (lf 927853678659469340) (lf 6912598055) (lf 6912598055)) (node (lf 8191291231262545068174) (lf 8855464093750886432854) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510795824) (lf 101164599672846) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 138547391594503))) (node (node (node (lf 1613957) (lf 1144009971790233646) (lf 1613957) (lf 1613957)) (node (lf 1482805) (lf 126450682986540) (lf 1482805) (lf 1482805)) (node (lf 136904298930329) (lf 124805308432416) (lf 136904298930329) (lf 136904298930329)) (node (lf 9187586568371679461560) (lf 14899396630) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5435957263) (lf 1135020364721520718) (lf 5435957263) (lf 5435957263)) (node (lf 12685090977) (lf 8486421107193269551156) (lf 12685090977) (lf 12685090977)) (node (lf 9003056068993060733092) (lf 1022420481854636088) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440943) (lf 882809991575666724) (lf 3440943) (lf 3440943))) (node (node (lf 12416458905) (lf 1144040758115811430) (lf 12416458905) (lf 12416458905)) (node (lf 13758980291) (lf 9371972922318135263308) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 972862191303327756) (lf 1663147) (lf 1663147)) (node (lf 3539301) (lf 127557308317776) (lf 3539301) (lf 3539301))) (node (node (lf 7046897705) (lf 1144027563506122780) (lf 7046897705) (lf 7046897705)) (node (lf 132505178595533) (lf 9298276031209849946212) (lf 132505178595533) (lf 132505178595533)) (node (lf 811091) (lf 7969669061156398088212) (lf 811091) (lf 811091)) (lf 9060384796))) (node (node (node (lf 79791760605869320014184452) (lf 1035926879402246196) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 9002857885867424759956) (lf 1144039658134208556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 138553499295948) (lf 1022408385615937568) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054572732) (lf 846777895350665272) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14027202705) (lf 131950321729620) (lf 14027202705) (lf 14027202705)) (node (lf 97926681079912863791333380) (lf 8855401024664405458996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 1044959920737026108) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440955) (lf 7231970450385677025328) (lf 3440955) (lf 3440955))) (node (node (lf 2214780943) (lf 113254932512796) (lf 2214780943) (lf 2214780943)) (node (lf 121510062301387) (lf 9298239990318203011150) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484325) (lf 999902480764993548) (lf 16980484325) (lf 16980484325)) (lf 3408241)) (node (node (lf 95668988559498) (lf 1117015860944044060) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728595) (lf 1022407284762116108) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 87970862596116) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 139647037456412))) (node (node (node (lf 7379454317793767374980) (lf 112155823800325) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16711622837) (lf 918829987132964910) (lf 16711622837) (lf 16711622837)) (node (lf 123710025212121) (lf 1130506871569350692) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227907) (lf 855774099891585056) (lf 3227907) (lf 3227907))) (node (node (lf 83417800140907063963435012) (lf 1080981567239487574) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 127008023109831) (lf 9298276004821570879540) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803273) (lf 1044959922079203408) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440975) (lf 882809993186279484) (lf 3440975) (lf 3440975))) (node (node (lf 11476983971) (lf 1026916379263352860) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898083468) (lf 1035953265466703956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194319) (lf 82472901722126) (lf 16175194319) (lf 16175194319)) (lf 3391869)) (node (node (lf 97318524510375) (lf 963865983540641836) (lf 97318524510375) (lf 97318524510375)) (node (lf 1761367) (lf 936826794463068174) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 999902481301864468) (lf 16980549813) (lf 16980549813)) (lf 131950321729580))))) (node (node (node (node (node (lf 90119) (lf 138547525812268) (lf 90119) (lf 90119)) (node (lf 105015240155279) (lf 1135002771930857516) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104419557713690646) (lf 16845488142) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8121147479) (lf 107762072190996) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476770955) (lf 1026932871938015237) (lf 11476770955) (lf 11476770955)) (node (lf 21072674858) (lf 9298077843139431333934) (lf 21072674858) (lf 21072674858)) (node (lf 123710025113761) (lf 1022435873675477028) (lf 123710025113761) (lf 123710025113761)) (node (lf 3383707) (lf 101165807632416) (lf 3383707) (lf 3383707))) (node (node (lf 810731505810817156) (lf 1135024762902249558) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8486466157489704943750) (lf 8412643151291691417676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150634525732254580904) (lf 1044959922616074328) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391829) (lf 14765490236) (lf 3391829) (lf 3391829))) (node (node (lf 55528894308389) (lf 1144009971319816220) (lf 55528894308389) (lf 55528894308389)) (node (lf 100949364581849158054887438) (lf 1080990361923141716) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718415) (lf 6493974567954688507918) (lf 17114718415) (lf 17114718415)) (lf 3539325))) (node (node (node (lf 1597587) (lf 1026916379263352837) (lf 1597587) (lf 1597587)) (node (lf 11216124826914795094032) (lf 1026932871938015276) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287348821) (lf 1022405086409916438) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528305946681) (lf 90170020102166) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 81605370723237347941498886) (lf 113258758045774) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16980091061) (lf 9371972905825460846638) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 1022420481317765168) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 91270471270436) (lf 3408159) (lf 3408159))) (node (node (lf 5972893717) (lf 1135032458745249797) (lf 5972893717) (lf 5972893717)) (node (lf 14564270277) (lf 9150548943038434689100) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 6493920523659648335884) (lf 2056429) (lf 2056429)) (node (lf 3490139) (lf 127556503011396) (lf 3490139) (lf 3490139))) (node (node (lf 1035923583015338118) (lf 1080976068271767580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712209) (lf 9298239994716249522262) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 7674728318260832927758) (lf 132506789224625) (lf 132506789224625)) (lf 95666437472284))) (node (node (node (lf 581639) (lf 98961684070405) (lf 581639) (lf 581639)) (node (lf 64324987297813) (lf 1035945568885194796) (lf 64324987297813) (lf 64324987297813)) (node (lf 9150593986187843141784) (lf 15235268762) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2072701) (lf 104464343318560) (lf 2072701) (lf 2072701))) (node (node (lf 5436088337) (lf 117653516222469) (lf 5436088337) (lf 5436088337)) (node (lf 104466222547104) (lf 9150512901047276126260) (lf 104466222547104) (lf 104466222547104)) (node (lf 108203214782563847118798886) (lf 124809335210040) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424565) (lf 114360215797796) (lf 3424565) (lf 3424565))) (node (node (lf 1269906) (lf 1144046255673950320) (lf 1269906) (lf 1269906)) (node (lf 1679437) (lf 963883575726997582) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 999887087601975308) (lf 7584194637) (lf 7584194637)) (node (lf 3539303) (lf 15571058792) (lf 3539303) (lf 3539303))) (node (node (lf 11879653541) (lf 131948912214044) (lf 11879653541) (lf 11879653541)) (node (lf 132506252353741) (lf 9372026979807314968678) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007251) (lf 828747003764080660) (lf 2007251) (lf 2007251)) (lf 126450682527749))) (node (node (node (lf 1646727) (lf 1116991671687872519) (lf 1646727) (lf 1646727)) (node (lf 170432221610022) (lf 1144046255204073516) (lf 170432221610022) (lf 170432221610022)) (node (lf 140202833862863) (lf 1022424878290599968) (lf 140202833862863) (lf 140202833862863)) (node (lf 210015244697710) (lf 12617728060) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 10403094675) (lf 138547391594580) (lf 10403094675) (lf 10403094675)) (node (lf 1026930679425286276) (lf 8486529193584326639668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 2056382) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 12752126000) (lf 3547567) (lf 3547567))) (node (node (lf 6509830173) (lf 126450682658844) (lf 6509830173) (lf 6509830173)) (node (lf 114912724033677) (lf 1035945568885194836) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751535) (lf 12751831052) (lf 8523751535) (lf 8523751535)) (lf 3424627)) (node (node (lf 90673421238059478307651620) (lf 1080990361923141660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134467) (lf 1022431474018287628) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 90169885884436) (lf 8121131061) (lf 8121131061)) (lf 112159112134700)))) (node (node (node (node (lf 1138821) (lf 139647037456428) (lf 1138821) (lf 1138821)) (node (lf 105015105904783) (lf 98961684070444) (lf 105015105904783) (lf 105015105904783)) (node (lf 122610110881991) (lf 1022413882368851988) (lf 122610110881991) (lf 122610110881991)) (node (lf 1040503) (lf 114359142055956) (lf 1040503) (lf 1040503))) (node (node (lf 13624270987) (lf 1080976068271767557) (lf 13624270987) (lf 13624270987)) (node (lf 2572330) (lf 8486430111093989425198) (lf 2572330) (lf 2572330)) (node (lf 123709622460577) (lf 1022420480646676518) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260681) (lf 1044939577892864032) (lf 3260681) (lf 3260681))) (node (node (lf 712727) (lf 1026943869269082208) (lf 712727) (lf 712727)) (node (lf 7047028807) (lf 9371873843126332932172) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 2056412) (lf 893027) (lf 893027)) (node (lf 3408215) (lf 1802430) (lf 3408215) (lf 3408215))) (node (node (lf 810740302977712260) (lf 963869282075574300) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 114912858300559) (lf 1117024657037197396) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913489) (lf 7674584203072756809742) (lf 62129856913489) (lf 62129856913489)) (lf 3441023))) (node (node (node (lf 106501) (lf 1080959577006932014) (lf 106501) (lf 106501)) (node (lf 16174686383) (lf 1135019264605519916) (lf 16174686383) (lf 16174686383)) (node (lf 103971162662587912732344344) (lf 1022420479572934678) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905775456473) (lf 103364159832086) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7600842263877932630150) (lf 1026933971449659397) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819341497) (lf 9298276001523035996206) (lf 12819341497) (lf 12819341497)) (node (lf 107598382910851810972958756) (lf 1022425978875985968) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227941) (lf 96768029491236) (lf 3227941) (lf 3227941))) (node (node (lf 10268893333) (lf 1144039658604183652) (lf 10268893333) (lf 10268893333)) (node (lf 15638143177) (lf 8486511192379956658252) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 693636815382560780) (lf 2056431) (lf 2056431)) (node (lf 3473761) (lf 14899789894) (lf 3473761) (lf 3473761))) (node (node (lf 3825541159) (lf 113255335444508) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192783) (lf 8486529217773582450784) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367650955440) (lf 114358739402766) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 98965106622492))) (node (node (node (lf 1630343) (lf 1008905281503756340) (lf 1630343) (lf 1630343)) (node (lf 11363716799950764670996) (lf 1026943867054456876) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 2834506) (lf 15235514522) (lf 2834506) (lf 2834506)) (node (lf 208915598770236) (lf 122056529362976) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 11879456911) (lf 125351037140997) (lf 11879456911) (lf 11879456911)) (node (lf 13356277955) (lf 1008905279020630068) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 16845832248) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408183) (lf 7231970444888118886438) (lf 3408183) (lf 3408183))) (node (node (lf 18143888187405) (lf 1144050653854679160) (lf 18143888187405) (lf 18143888187405)) (node (lf 59928551661581) (lf 1080977167783460942) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693613) (lf 6936723446222775697420) (lf 7315693613) (lf 7315693613)) (lf 3359083)) (node (node (lf 15637815465) (lf 1026938369496236060) (lf 15637815465) (lf 15637815465)) (node (lf 132506252353681) (lf 9372063014101892137072) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023635) (lf 120956615032852) (lf 2023635) (lf 2023635)) (lf 136347495137287))) (node (node (node (lf 1646725) (lf 1144013269854748677) (lf 1646725) (lf 1646725)) (node (lf 3825639465) (lf 810743596075876398) (lf 3825639465) (lf 3825639465)) (node (lf 139653010940118) (lf 124809335013408) (lf 139653010940118) (lf 139653010940118)) (node (lf 140204310257855) (lf 13959905360) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013723795) (lf 139646433132551) (lf 12013723795) (lf 12013723795)) (node (lf 56630687948871) (lf 9371972909123995729972) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835916005) (lf 1022435875957178438) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211591) (lf 114361021104176) (lf 3211591) (lf 3211591))) (node (node (lf 15100813465) (lf 139646432804892) (lf 15100813465) (lf 15100813465)) (node (lf 130305886822541) (lf 1144031961552699476) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 14765096972) (lf 7449927759) (lf 7449927759)) (lf 3252619)) (node (node (lf 1433647) (lf 1144046255204073500) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 15234859020) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 91269397528596) (lf 7852564565) (lf 7852564565)) (lf 8926167084)))) (node (node (node (node (lf 1138823) (lf 927837185984806917) (lf 1138823) (lf 1138823)) (node (lf 8781442908838841073806) (lf 1035926877187244076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976631447) (lf 1130511268542185492) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114800375) (lf 127553281785876) (lf 17114800375) (lf 17114800375))) (node (node (lf 81000833945388945089052676) (lf 1135019264605519877) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8389107765) (lf 1026916379263664174) (lf 8389107765) (lf 8389107765)) (node (lf 1013431976446263456) (lf 936839988602601510) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244301) (lf 118757993938976) (lf 3244301) (lf 3244301))) (node (node (lf 117657878806662) (lf 1144037459580928096) (lf 117657878806662) (lf 117657878806662)) (node (lf 5973352521) (lf 1080976068271833164) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 16846225512) (lf 909387) (lf 909387)) (node (lf 3178841) (lf 999907982081310788) (lf 3178841) (lf 3178841))) (node (node (lf 1026919682362613892) (lf 1116991671687872540) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 122609439662223) (lf 1144050653250650196) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577312605488510992464) (lf 91268994875406) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 113258757996549))) (node (node (node (lf 1155205) (lf 1135002772535476270) (lf 1155205) (lf 1155205)) (node (lf 1080961229026295952) (lf 117653516222508) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 136904298930391) (lf 138003608682518) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521933528) (lf 114359276273686) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1140973581) (lf 1080977169192976462) (lf 1140973581) (lf 1140973581)) (node (lf 12819308705) (lf 918833285667848244) (lf 12819308705) (lf 12819308705)) (node (lf 9003074085041039229124) (lf 124809335144496) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457325) (lf 7231970443788607258660) (lf 3457325) (lf 3457325))) (node (node (lf 10805780629) (lf 1117019160485757030) (lf 10805780629) (lf 10805780629)) (node (lf 614467) (lf 8855464088253328293964) (lf 614467) (lf 614467)) (node (lf 1859755) (lf 846761401736724492) (lf 1859755) (lf 1859755)) (node (lf 3424613) (lf 122060556337232) (lf 3424613) (lf 3424613))) (node (node (lf 7046766629) (lf 1080977167783411740) (lf 7046766629) (lf 7046766629)) (node (lf 101553901350691461298454544) (lf 9298194966416557129828) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958547) (lf 14899331086) (lf 958547) (lf 958547)) (lf 113258757996572))) (node (node (node (lf 598021) (lf 1026919677798285319) (lf 598021) (lf 598021)) (node (lf 134702591025317) (lf 1080989262411497516) (lf 134702591025317) (lf 134702591025317)) (node (lf 138553499295948) (lf 1261667) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104127525053) (lf 120958091477040) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14026940557) (lf 126452763508820) (lf 14026940557) (lf 14026940557)) (node (lf 1613893) (lf 1116991671688134708) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 1022431477239513148) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227961) (lf 1044939578295517222) (lf 3227961) (lf 3227961))) (node (node (lf 1279055281669775380) (lf 95660598984732) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 12249124497688531386380) (lf 9298122896727891165262) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175177957) (lf 96766418878476) (lf 16175177957) (lf 16175177957)) (lf 3539307)) (node (node (lf 368683) (lf 1135024762163740700) (lf 368683) (lf 368683)) (node (lf 8855446076609906966672) (lf 1022398488668962828) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2056371) (lf 6789122476433113088020) (lf 2056371) (lf 2056371)) (lf 139646432673797))) (node (node (node (lf 1384601) (lf 927853678659469317) (lf 1384601) (lf 1384601)) (node (lf 11511308765289616048152) (lf 9297969756748374245422) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1843297) (lf 1022408385884373028) (lf 1843297) (lf 1843297)) (node (lf 1148555360443547838) (lf 127558248251496) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 29139004465171) (lf 1026938369496236039) (lf 29139004465171) (lf 29139004465171)) (node (lf 127008023060679) (lf 9371981916323250487348) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388489) (lf 1022435876628267088) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457357) (lf 103366441533496) (lf 3457357) (lf 3457357))) (node (node (lf 11208532131) (lf 95663149137948) (lf 11208532131) (lf 11208532131)) (node (lf 8707800064226900869260) (lf 1117015860944044116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 999880490666328078) (lf 7449731119) (lf 7449731119)) (lf 3187075)) (node (node (lf 11142328842871013457958) (lf 810743593928343596) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 102762974708232082422267924) (lf 1022405085873045518) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712114405) (lf 7969822183543728963604) (lf 16712114405) (lf 16712114405)) (lf 126450682658821)))) (node (node (node (node (lf 1204363) (lf 95666572001326) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 1144013269854748716) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 1044959918052671508) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783959) (lf 10335993878) (lf 17114783959) (lf 17114783959))) (node (node (lf 112159649513604) (lf 1144026463994478599) (lf 112159649513604) (lf 112159649513604)) (node (lf 33538661785629) (lf 1144009971320127534) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876195) (lf 1044959919260631078) (lf 1876195) (lf 1876195)) (node (lf 3375389) (lf 127554087092256) (lf 3375389) (lf 3375389))) (node (node (lf 3825410071) (lf 1080989263820882020) (lf 3825410071) (lf 3825410071)) (node (lf 14027399367) (lf 8265105227498765598796) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 7674485122781442850828) (lf 614443) (lf 614443)) (node (lf 3359067) (lf 114362363281476) (lf 3359067) (lf 3359067))) (node (node (lf 783718705347707014) (lf 112155823800348) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8781587041621250719886) (lf 9150611998930776129622) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074449) (lf 990895281644470286) (lf 132507192074449) (lf 132507192074449)) (lf 139647037456389))) (node (node (node (lf 1105927) (lf 1144009971924451374) (lf 1105927) (lf 1105927)) (node (lf 33538930286629) (lf 131948912214060) (lf 33538930286629) (lf 33538930286629)) (node (lf 1117015867454570696) (lf 124805711085606) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531562716496056) (lf 127553416003606) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2214731789) (lf 1135020364855738446) (lf 2214731789) (lf 2214731789)) (node (lf 12685025441) (lf 8855355988668131672116) (lf 12685025441) (lf 12685025441)) (node (lf 9003074083391570215076) (lf 124807321944120) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457327) (lf 936853187104210980) (lf 3457327) (lf 3457327))) (node (node (lf 14563942553) (lf 1144040758250029158) (lf 14563942553) (lf 14563942553)) (node (lf 13758980235) (lf 8855473095452583051340) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 120956614967308) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3359079) (lf 14765719640) (lf 3359079) (lf 3359079))) (node (node (lf 11342766245) (lf 117653516222492) (lf 11342766245) (lf 11342766245)) (node (lf 132505178595529) (lf 9372063007504822370404) (lf 132505178595529) (lf 132505178595529)) (node (lf 1666396741098553426) (lf 999881590580625428) (lf 1666396741098553426) (lf 1666396741098553426)) (lf 117656804573212))) (node (node (node (lf 1106053) (lf 1080962874132037637) (lf 1106053) (lf 1106053)) (node (lf 9002839869819446395028) (lf 1117019159478976556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16913244364) (lf 1022413883174158368) (lf 16913244364) (lf 16913244364)) (node (lf 1139548160517701820) (lf 12349292600) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 7674638256168252850316) (lf 136347495596037) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 125907840311491) (lf 9150548929844295155764) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498697) (lf 15235252284) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473723) (lf 990895283926171696) (lf 3473723) (lf 3473723))) (node (node (lf 19193397270) (lf 5637505052) (lf 19193397270) (lf 19193397270)) (node (lf 114912724082829) (lf 9298276019115222040654) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 103363488743436) (lf 15906676941) (lf 15906676941)) (lf 3457393)) (node (node (lf 33538393350181) (lf 1035953265466703900) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839167571) (lf 1022418279878557708) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 6936714443421567451156) (lf 2007157) (lf 2007157)) (lf 95660598984709))) (node (node (node (lf 1138699) (lf 112159112200268) (lf 1138699) (lf 1138699)) (node (lf 136901614280857) (lf 8265060175009817395246) (lf 136901614280857) (lf 136901614280857)) (node (lf 123710025212113) (lf 124807321780260) (lf 123710025212113) (lf 123710025212113)) (node (lf 3416479) (lf 855775199403229216) (lf 3416479) (lf 3416479))) (node (node (lf 83418980732527781374738436) (lf 1117010363385823237) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7896134315035445444742) (lf 9372062981116543303732) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803241) (lf 15235416144) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457359) (lf 990899682778054716) (lf 3457359) (lf 3457359))) (node (node (lf 12013887651) (lf 1035923578652311580) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 1080989262411497556) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 720660612304338958) (lf 16175194287) (lf 16175194287)) (lf 3416479)) (node (node (lf 105015240155307) (lf 1026916379263352876) (lf 105015240155307) (lf 105015240155307)) (node (lf 48934106488855) (lf 1022431474152505358) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 103364025614356) (lf 16443547829) (lf 16443547829)) (lf 136347495268357))))) (node (node (node (node (node (lf 155659) (lf 139646432804869) (lf 155659) (lf 155659)) (node (lf 131404458762415) (lf 1144009971319816236) (lf 131404458762415) (lf 131404458762415)) (node (lf 12618104419007622332438) (lf 124804905730068) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991351) (lf 999907978860085268) (lf 991351) (lf 991351))) (node (node (lf 13624254603) (lf 1026932874152804428) (lf 13624254603) (lf 13624254603)) (node (lf 2572348) (lf 9371864819434403758126) (lf 2572348) (lf 2572348)) (node (lf 123709890961617) (lf 1044959919126413348) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178761) (lf 999902482107170848) (lf 3178761) (lf 3178761))) (node (node (lf 98966046916740) (lf 1144031961552699397) (lf 98966046916740) (lf 98966046916740)) (node (lf 1646665) (lf 8486430127586663841868) (lf 1646665) (lf 1646665)) (node (lf 9150666052579047833768) (lf 15235481688) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424597) (lf 127555966140476) (lf 3424597) (lf 3424597))) (node (node (lf 55528894341157) (lf 918833285130780700) (lf 55528894341157) (lf 55528894341157)) (node (lf 12322920481182758551566) (lf 1117019159478976596) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718383) (lf 7674566188674247294990) (lf 17114718383) (lf 17114718383)) (lf 3359103))) (node (node (node (lf 1597603) (lf 1026916381478387758) (lf 1597603) (lf 1597603)) (node (lf 11216124826914660876304) (lf 1035940071326973996) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526426882133) (lf 1022407285433204758) (lf 66526426882133) (lf 66526426882133)) (node (lf 66527500640313) (lf 7305658333195195957270) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 113811198713999) (lf 963883578881130574) (lf 113811198713999) (lf 113811198713999)) (node (lf 16912982196) (lf 8855473078959908634670) (lf 16912982196) (lf 16912982196)) (node (lf 57731139018789) (lf 1130506872374657072) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490079) (lf 855780697229885476) (lf 3490079) (lf 3490079))) (node (node (lf 3825475609) (lf 1135032459349426276) (lf 3825475609) (lf 3825475609)) (node (lf 15638012101) (lf 9298122895628379537484) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 7674512144379207122956) (lf 1941707) (lf 1941707)) (node (lf 3539291) (lf 8560226107782356140102) (lf 3539291) (lf 3539291))) (node (node (lf 1384489) (lf 1117004865827602460) (lf 1384489) (lf 1384489)) (node (lf 53331750412365) (lf 9372026971011221946454) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919587536) (lf 999906878945787918) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 95666571690012))) (node (node (node (lf 1171591) (lf 98964972666932) (lf 1171591) (lf 1171591)) (node (lf 11363716799950966136868) (lf 1080981565829988396) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1117015867454455960) (lf 124807858569286) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 208915598835820) (lf 936836693758705696) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 5436219409) (lf 117656670355540) (lf 5436219409) (lf 5436219409)) (node (lf 104465954111648) (lf 9298086853637220974644) (lf 104465954111648) (lf 104465954111648)) (node (lf 108203214782563297027211302) (lf 138003608961080) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473717) (lf 118758262374436) (lf 3473717) (lf 3473717))) (node (node (lf 1269898) (lf 1135043453861691397) (lf 1269898) (lf 1269898)) (node (lf 44535388921869) (lf 1008919572671791182) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194605) (lf 87970325725196) (lf 7584194605) (lf 7584194605)) (node (lf 3260777) (lf 15571075176) (lf 3260777) (lf 3260777))) (node (node (lf 12416524453) (lf 136347495596060) (lf 12416524453) (lf 12416524453)) (node (lf 123709085556881) (lf 9298276032309361573990) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 846761402273595412) (lf 2007219) (lf 2007219)) (lf 126452897726492))) (node (node (node (lf 1187973) (lf 1135006070465789957) (lf 1187973) (lf 1187973)) (node (lf 170432221610006) (lf 1144050653250650156) (lf 170432221610006) (lf 170432221610006)) (node (lf 140202699579599) (lf 1022425977802244128) (lf 140202699579599) (lf 140202699579599)) (node (lf 25636626550) (lf 14899724442) (lf 25636626550) (lf 25636626550))) (node (node (lf 12013707411) (lf 138546787287047) (lf 12013707411) (lf 12013707411)) (node (lf 1026932878448541828) (lf 8855464075059188760628) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807751456828358694338600) (lf 15235317828) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195205) (lf 7674728336952530599984) (lf 3195205) (lf 3195205))) (node (node (lf 6509830169) (lf 131948911886364) (lf 6509830169) (lf 6509830169)) (node (lf 121510062301325) (lf 1080981565829988436) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211023) (lf 108861046964236) (lf 7584211023) (lf 7584211023)) (lf 3473779)) (node (node (lf 90673421184014633310388236) (lf 1117019159478976540) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117661905731730) (lf 1022435872064864268) (lf 117661905731730) (lf 117661905731730)) (node (lf 8389566565) (lf 6936723450620822208532) (lf 8389566565) (lf 8389566565)) (lf 113254932512773)))) (node (node (node (node (lf 1204357) (lf 810743599364210734) (lf 1204357) (lf 1204357)) (node (lf 105015105872015) (lf 963869282075574316) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804653084887) (lf 1022418280415428628) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 118757188632596) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155085) (lf 1080976069681348684) (lf 1155085) (lf 1155085)) (node (lf 1548349) (lf 9298086850338686091310) (lf 1548349) (lf 1548349)) (node (lf 1013431976714764496) (lf 138001461329958) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293449) (lf 12751994912) (lf 3293449) (lf 3293449))) (node (node (lf 83573018345606) (lf 1026943869403299936) (lf 83573018345606) (lf 83573018345606)) (node (lf 5436416069) (lf 963882476215369804) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 1859806) (lf 893003) (lf 893003)) (node (lf 3424599) (lf 127558248546408) (lf 3424599) (lf 3424599))) (node (node (lf 1026913085091496068) (lf 1026919677798285340) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 122609573945543) (lf 1135039055815114836) (lf 122609573945543) (lf 122609573945543)) (node (lf 62129856716849) (lf 90169483231246) (lf 62129856716849) (lf 62129856716849)) (lf 3473791))) (node (node (node (lf 172037) (lf 1116988374025961518) (lf 172037) (lf 172037)) (node (lf 132503030849681) (lf 1144026463994478636) (lf 132503030849681) (lf 132503030849681)) (node (lf 103972048106303450790821912) (lf 1022425977131155478) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905641238745) (lf 972881983183716374) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 927837190414786694) (lf 1026933973664432206) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12819341489) (lf 9372062977818008420398) (lf 12819341489) (lf 12819341489)) (node (lf 107598678076771388835266596) (lf 936845486160740400) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326245) (lf 6936804524210208047140) (lf 3326245) (lf 3326245))) (node (node (lf 10805780631) (lf 1144039658738401380) (lf 10805780631) (lf 10805780631)) (node (lf 5302231115) (lf 8855446073854818779212) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 720660612170121228) (lf 1958091) (lf 1958091)) (node (lf 3514795) (lf 127556637229126) (lf 3514795) (lf 3514795))) (node (node (lf 7046766631) (lf 963883575726948380) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192781) (lf 9371972933313251541088) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085497268139327664) (lf 999917874062229518) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 112155286536197))) (node (node (node (lf 139269) (lf 1008905281637974068) (lf 139269) (lf 139269)) (node (lf 103915996995749) (lf 1117015860944044076) (lf 103915996995749) (lf 103915996995749)) (node (lf 23220338762) (lf 14899429475) (lf 23220338762) (lf 23220338762)) (node (lf 1711436585663037500) (lf 10738679840) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14026940559) (lf 125353251864660) (lf 14026940559) (lf 14026940559)) (node (lf 14161584323) (lf 1026919677798547508) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 124807321976892) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424567) (lf 990895283255083046) (lf 3424567) (lf 3424567))) (node (node (lf 33537319477269) (lf 1144052852273938437) (lf 33537319477269) (lf 33537319477269)) (node (lf 12249124497688531386436) (lf 1117005965339295822) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389501005) (lf 7674593209172499939340) (lf 8389501005) (lf 8389501005)) (lf 3391851)) (node (node (lf 15637881001) (lf 1035945568885194780) (lf 15637881001) (lf 15637881001)) (node (lf 8855446076609906966728) (lf 9372081028500401651824) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023603) (lf 122056126660628) (lf 2023603) (lf 2023603)) (lf 138546786828293))) (node (node (node (lf 1253521) (lf 1144013270325116980) (lf 1253521) (lf 1253521)) (node (lf 3825639449) (lf 7896017207143898185774) (lf 3825639449) (lf 3825639449)) (node (lf 139653010940110) (lf 1044959918857977888) (lf 139653010940110) (lf 139653010940110)) (node (lf 140203773386943) (lf 14496776280) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14161207443) (lf 139647037456468) (lf 14161207443) (lf 14161207443)) (node (lf 98530627489893313900199942) (lf 8855473082258443518004) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803303) (lf 1044959921408114758) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342663) (lf 1044956071641022512) (lf 3342663) (lf 3342663))) (node (node (lf 15100813457) (lf 810743593928343580) (lf 15100813457) (lf 15100813457)) (node (lf 130306960629901) (lf 1026943867054456916) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 14899314700) (lf 7449927727) (lf 7449927727)) (lf 3408249)) (node (node (lf 26941189349415) (lf 1135043453861691420) (lf 26941189349415) (lf 26941189349415)) (node (lf 12544308436063486623812) (lf 16845471756) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852564533) (lf 7674638249566820237332) (lf 7852564533) (lf 7852564533)) (lf 117656670355500)))) (node (node (node (node (lf 1204359) (lf 927837189676056622) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715651726) (lf 1080962874132037676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609976533143) (lf 1022425976996937748) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130791) (lf 792718206879268886) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017446539126980612) (lf 1135019265209892940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4094009373) (lf 1080959575597416494) (lf 4094009373) (lf 4094009373)) (node (lf 1013430876934635680) (lf 1022431475763118118) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244303) (lf 14765260832) (lf 3244303) (lf 3244303))) (node (node (lf 1253401) (lf 1035953267547095140) (lf 1253401) (lf 1253401)) (node (lf 7047094345) (lf 1117004865827668044) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 5460875833932270125068) (lf 909355) (lf 909355)) (node (lf 3227993) (lf 7969930296323065118788) (lf 3227993) (lf 3227993))) (node (node (lf 1368103) (lf 1135006070465789980) (lf 1368103) (lf 1368103)) (node (lf 131406606491791) (lf 1144052852273938516) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577312605488510992432) (lf 7674638246268285353998) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 9060384773))) (node (node (node (lf 1220741) (lf 1135002772669693998) (lf 1220741) (lf 1220741)) (node (lf 12148170915) (lf 123151745450028) (lf 12148170915) (lf 12148170915)) (node (lf 136903762043033) (lf 15234940950) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521933496) (lf 14765178902) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214731791) (lf 1117005966212005966) (lf 2214731791) (lf 2214731791)) (node (lf 12819243169) (lf 7896125296833490157620) (lf 12819243169) (lf 12819243169)) (node (lf 9003074085041039229092) (lf 15235153968) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522861) (lf 990895283120865316) (lf 3522861) (lf 3522861))) (node (node (lf 12416393365) (lf 1135033558861054054) (lf 12416393365) (lf 12416393365)) (node (lf 614411) (lf 9150611993433217990732) (lf 614411) (lf 614411)) (node (lf 2056395) (lf 104463940550668) (lf 2056395) (lf 2056395)) (node (lf 3457381) (lf 14765654096) (lf 3457381) (lf 3457381))) (node (node (lf 3825606697) (lf 1117005965339246620) (lf 3825606697) (lf 3825606697)) (node (lf 101553901350691461164236816) (lf 9371981942711529554020) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974947) (lf 127552879132686) (lf 974947) (lf 974947)) (lf 5637373957))) (node (node (node (lf 204817) (lf 1026919680147488820) (lf 204817) (lf 204817)) (node (lf 6936804533563976614036) (lf 1117018059967332396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15034196172) (lf 1859738) (lf 15034196172) (lf 15034196172)) (node (lf 1139548161054703836) (lf 122057603104816) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11879587985) (lf 126452897726548) (lf 11879587985) (lf 11879587985)) (node (lf 55531042086981) (lf 1135006070466052148) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 1022435875286089788) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 127554489745446) (lf 3359035) (lf 3359035))) (node (node (lf 1279055281669775372) (lf 98959536521244) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 12249124496039062568972) (lf 9298185947122674466894) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980517101) (lf 7674674273965792755724) (lf 16980517101) (lf 16980517101)) (lf 3285391)) (node (node (lf 385067) (lf 1144031961552699420) (lf 385067) (lf 385067)) (node (lf 8855446076609906933904) (lf 1022399588180606988) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1859795) (lf 7969714097152671875092) (lf 1859795) (lf 1859795)) (lf 139646903238684))) (node (node (node (lf 1646745) (lf 927853682350473292) (lf 1646745) (lf 1646745)) (node (lf 12416622761) (lf 9371756733043346669614) (lf 12416622761) (lf 12416622761)) (node (lf 53332287299617) (lf 1022418281489170468) (lf 53332287299617) (lf 53332287299617)) (node (lf 1148555359906676926) (lf 1818778) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 46732801155093) (lf 1035945570965700694) (lf 46732801155093) (lf 46732801155093)) (node (lf 127007486173379) (lf 9150666023434607001652) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835899593) (lf 124809335406672) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490125) (lf 936853188446388280) (lf 3490125) (lf 3490125))) (node (node (lf 11476967587) (lf 963865983540641820) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898132620) (lf 1135030259721961556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194343) (lf 81373390077966) (lf 16175194343) (lf 16175194343)) (lf 3219847)) (node (node (lf 11142328842871013457934) (lf 918829986595848236) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12544308434414017740820) (lf 1022413881966198798) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114357) (lf 101165002326036) (lf 16712114357) (lf 16712114357)) (lf 126452763508780)))) (node (node (node (node (lf 1335435) (lf 963865983540641797) (lf 1335435) (lf 1335435)) (node (lf 26941189365777) (lf 927853678659469356) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076770979996205891734) (lf 15234924564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 7969714098252183502870) (lf 16577781975) (lf 16577781975))) (node (node (lf 112159850864772) (lf 1144026464598868044) (lf 112159850864772) (lf 112159850864772)) (node (lf 68723570810925) (lf 8855401021365870575662) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892579) (lf 15235072038) (lf 1892579) (lf 1892579)) (node (lf 3440925) (lf 6936723459416915230756) (lf 3440925) (lf 3440925))) (node (node (lf 5972893719) (lf 1117018059967332357) (lf 5972893719) (lf 5972893719)) (node (lf 14564270279) (lf 8412679180088710447180) (lf 14564270279) (lf 14564270279)) (node (lf 13355938164704931299370) (lf 78074720927756) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3391835) (lf 8560262135479863541828) (lf 3391835) (lf 3391835))) (node (node (lf 8486285992611741450374) (lf 963882476215304220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125297806) (lf 8855473100950141190230) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191877809) (lf 103363622961166) (lf 132507191877809) (lf 132507191877809)) (lf 2953019397))) (node (node (node (lf 122887) (lf 918833285130780677) (lf 122887) (lf 122887)) (node (lf 33538930286613) (lf 136347495596076) (lf 33538930286613) (lf 33538930286613)) (node (lf 1008925627905540248) (lf 124806382174256) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121530463204868280) (lf 747685509408800800) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 3288473613) (lf 1144027563506122757) (lf 3288473613) (lf 3288473613)) (node (lf 12416589985) (lf 9150503893848021368884) (lf 12416589985) (lf 12416589985)) (node (lf 1892455) (lf 1022425979412856888) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 122058542710820) (lf 3244337) (lf 3244337))) (node (node (lf 14564139161) (lf 1135039055815114757) (lf 14564139161) (lf 14564139161)) (node (lf 13893198019) (lf 9371981929517390020684) (lf 13893198019) (lf 13893198019)) (node (lf 1941613) (lf 1044919785341386764) (lf 1941613) (lf 1941613)) (node (lf 3408231) (lf 14899937368) (lf 3408231) (lf 3408231))) (node (node (lf 11879653543) (lf 123151745450012) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353743) (lf 9372081021903331885156) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023669) (lf 82473304375316) (lf 2023669) (lf 2023669)) (lf 123154228576284))) (node (node (node (lf 1187975) (lf 1080962875541815348) (lf 1187975) (lf 1187975)) (node (lf 9002857884217955877012) (lf 1135033558256893996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 138553499295948) (lf 1022418281220735008) (lf 138553499295948) (lf 138553499295948)) (node (lf 9335178535360133824700) (lf 120958896783420) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1204243) (lf 136348368306260) (lf 1204243) (lf 1204243)) (node (lf 125907840344261) (lf 9371909858729212428340) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 16845865020) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506491) (lf 103365904662576) (lf 3506491) (lf 3506491))) (node (node (lf 19193397262) (lf 117653515894812) (lf 19193397262) (lf 19193397262)) (node (lf 112713566560397) (lf 9372081009808703979598) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 882809989965053964) (lf 16980484301) (lf 16980484301)) (lf 3482023)) (node (node (lf 26941055082509) (lf 1080989262411497500) (lf 26941055082509) (lf 26941055082509)) (node (lf 696403) (lf 1022420478901846028) (lf 696403) (lf 696403)) (node (lf 8389599349) (lf 855774099086278676) (lf 8389599349) (lf 8389599349)) (lf 95666437472300))) (node (node (node (lf 1006739467) (lf 112155823800327) (lf 1006739467) (lf 1006739467)) (node (lf 16711622825) (lf 8412634127599762243630) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212065) (lf 138001461313572) (lf 123710025212065) (lf 123710025212065)) (node (lf 3449251) (lf 7674638256163890004000) (lf 3449251) (lf 3449251))) (node (node (lf 83418980840614172431630340) (lf 1117010364258517078) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8486430125394151096454) (lf 9372080995515052818484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063176) (lf 16846028880) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244369) (lf 107764756545596) (lf 3244369) (lf 3244369))) (node (node (lf 8338730055520019054755) (lf 1080959575597105180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535523106831) (lf 1117018059967332436) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718439) (lf 104463940567054) (lf 17114718439) (lf 17114718439)) (lf 3441021)) (node (node (lf 97318524510351) (lf 1035923578652311596) (lf 97318524510351) (lf 97318524510351)) (node (lf 47834326425623) (lf 124809334865934) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 882809990501924884) (lf 2023543) (lf 2023543)) (lf 136348368306220))))) (node (node (node (node (node (lf 548875) (lf 139646903238700) (lf 548875) (lf 548875)) (node (lf 131403519221903) (lf 918833285130780716) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110882003) (lf 1022407285298987028) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800679) (lf 108861583835156) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403045515) (lf 1035940073407561804) (lf 10403045515) (lf 10403045515)) (node (lf 21072674858) (lf 927837186387722286) (lf 21072674858) (lf 21072674858)) (node (lf 123709890961569) (lf 15235055652) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211529) (lf 103364830920736) (lf 3211529) (lf 3211529))) (node (node (lf 98966248267908) (lf 1144031962022789206) (lf 98966248267908) (lf 98966248267908)) (node (lf 4899528773) (lf 8855365009061525962828) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052578913616040) (lf 16846094424) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3473749) (lf 972885284402954308) (lf 3473749) (lf 3473749))) (node (node (lf 88255274378863047984037892) (lf 927840484519739420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12322920480632667160590) (lf 1135033558256894036) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040714415) (lf 6125057700878335901710) (lf 16040714415) (lf 16040714415)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 1035923580733145134) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702697) (lf 1080976068271767596) (lf 11879702697) (lf 11879702697)) (node (lf 66526963769431) (lf 1022408384944848918) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164312) (lf 96767089967126) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 783705509597364358) (lf 963883579015348302) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 17114325167) (lf 9298194936729743179822) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280644) (lf 104465416609840) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522847) (lf 7674638258362913259556) (lf 3522847) (lf 3522847))) (node (node (lf 5972959257) (lf 1135032459483644004) (lf 5972959257) (lf 5972959257)) (node (lf 14564335817) (lf 9371909871923351961676) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 990873291277369356) (lf 1941675) (lf 1941675)) (node (lf 3318163) (lf 114362497499206) (lf 3318163) (lf 3318163))) (node (node (lf 2751782949) (lf 1135019264605519900) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434573) (lf 9298276023513268551766) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919587504) (lf 107761669537806) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 98959536390149))) (node (node (node (lf 1237127) (lf 963869282075574277) (lf 1237127) (lf 1237127)) (node (lf 11363716799950966136852) (lf 1117010363385823276) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 23220338762) (lf 124808529657936) (lf 23220338762) (lf 23220338762)) (node (lf 1711436585663037500) (lf 972865490777735200) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 9731956877) (lf 123154228576340) (lf 9731956877) (lf 9731956877)) (node (lf 103366442483872) (lf 9371873829932193398836) (lf 103366442483872) (lf 103366442483872)) (node (lf 128108608413863) (lf 1044959920468590648) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506485) (lf 14899511332) (lf 3506485) (lf 3506485))) (node (node (lf 10403070090) (lf 1135043454465704056) (lf 10403070090) (lf 10403070090)) (node (lf 42336231399437) (lf 1026933971449708622) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 7674584201973245181964) (lf 8389501029) (lf 8389501029)) (lf 3309929)) (node (node (lf 15637749925) (lf 138546787287068) (lf 15637749925) (lf 15637749925)) (node (lf 132505178579089) (lf 9372063008604333998182) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056439) (lf 936833394821169172) (lf 2056439) (lf 2056439)) (lf 136347495137285))) (node (node (node (lf 1253509) (lf 1135006071070359604) (lf 1253509) (lf 1253509)) (node (lf 170432221462550) (lf 1144052852273938476) (lf 170432221462550) (lf 170432221462550)) (node (lf 1144037465621446862) (lf 1022431475360464928) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 25636626542) (lf 1556634) (lf 25636626542) (lf 25636626542))) (node (node (lf 14161191059) (lf 139646433132549) (lf 14161191059) (lf 14161191059)) (node (lf 1026932878649892996) (lf 9150611980239078457396) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108807751488355205353373736) (lf 16845930564) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342661) (lf 990899681972748336) (lf 3342661) (lf 3342661))) (node (node (lf 53328528777233) (lf 136347495268380) (lf 53328528777233) (lf 53328528777233)) (node (lf 130306155323533) (lf 1117010363385823316) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 114358605185036) (lf 7584210991) (lf 7584210991)) (lf 3506547)) (node (node (lf 90673421238059478307651596) (lf 1135033558256893980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933972369429) (lf 124809469067276) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566549) (lf 855775198597922836) (lf 8389566549) (lf 8389566549)) (lf 113258623778860)))) (node (node (node (node (lf 1335429) (lf 810743599498428462) (lf 1335429) (lf 1335429)) (node (lf 7010555477762724118670) (lf 1008905279020367916) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122610110881943) (lf 1022420479438716948) (lf 122610110881943) (lf 122610110881943)) (node (lf 974951) (lf 14765162516) (lf 974951) (lf 974951))) (node (node (lf 42333143965709) (lf 1117004865827602437) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094074925) (lf 963865983540953134) (lf 4094074925) (lf 4094074925)) (node (lf 1013431976714764448) (lf 1022424878693253158) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326217) (lf 107762877497376) (lf 3326217) (lf 3326217))) (node (node (lf 963853893275631750) (lf 1080987064797626464) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5973286981) (lf 1026932871938080844) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 2056414) (lf 892971) (lf 892971)) (node (lf 3473751) (lf 1818814) (lf 3473751) (lf 3473751))) (node (node (lf 8412526037914533249156) (lf 1035926877187244060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 122609573945487) (lf 1144046255204073556) (lf 122609573945487) (lf 122609573945487)) (node (lf 62129722695761) (lf 855775198195269646) (lf 62129722695761) (lf 62129722695761)) (lf 3506559))) (node (node (node (lf 303109) (lf 1116988374160179246) (lf 303109) (lf 303109)) (node (lf 16174686377) (lf 113255335444524) (lf 16174686377) (lf 16174686377)) (node (lf 103972048137830297584074776) (lf 1022431474689376278) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905641107641) (lf 12751912982) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 927837190347636870) (lf 1035941172919189582) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12819341473) (lf 9372080992216517935150) (lf 12819341473) (lf 12819341473)) (node (lf 128108474179749) (lf 1022431476434206768) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375405) (lf 101166076067876) (lf 3375405) (lf 3375405))) (node (node (lf 12416393367) (lf 1080990363332509798) (lf 12416393367) (lf 12416393367)) (node (lf 630859) (lf 9371954907919625748556) (lf 630859) (lf 630859)) (node (lf 1958059) (lf 792718206208180236) (lf 1958059) (lf 1958059)) (node (lf 3375461) (lf 999917878491414608) (lf 3375461) (lf 3375461))) (node (node (lf 3288670245) (lf 1008919572671741980) (lf 3288670245) (lf 3288670245)) (node (lf 101553310987325458780586000) (lf 9371981940512506298464) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974965) (lf 118756785979406) (lf 974965) (lf 974965)) (lf 112159246352412))) (node (node (node (lf 204805) (lf 1026919677798285317) (lf 204805) (lf 204805)) (node (lf 103916265447573) (lf 1144037459110920236) (lf 103916265447573) (lf 103916265447573)) (node (lf 23220338762) (lf 16846143642) (lf 23220338762) (lf 23220338762)) (node (lf 139104664527037) (lf 846766900234387492) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10805715085) (lf 125351037140999) (lf 10805715085) (lf 10805715085)) (node (lf 13624729795) (lf 1035926877187506228) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394278) (lf 1022424880169648188) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473719) (lf 103365233573926) (lf 3473719) (lf 3473719))) (node (node (lf 33537319477261) (lf 1144052852743716988) (lf 33537319477261) (lf 33537319477261)) (node (lf 12248998395249496195084) (lf 1135020364117213262) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389500973) (lf 7231916387398939181068) (lf 8389500973) (lf 8389500973)) (lf 3457387)) (node (node (lf 1400875) (lf 1080981565829988380) (lf 1400875) (lf 1400875)) (node (lf 8265082710607389065360) (lf 9372081032898448162936) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056419) (lf 1044919785878257684) (lf 2056419) (lf 2056419)) (lf 138547391594524))) (node (node (node (lf 1384593) (lf 1144013269854748679) (lf 1384593) (lf 1384593)) (node (lf 8120639541) (lf 8486313017503677579310) (lf 8120639541) (lf 8120639541)) (node (lf 1144037465621446862) (lf 15235022880) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1148555360443678942) (lf 14899970202) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 7748434236364146507923) (lf 1026938369496236037) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 98531217821732469624815622) (lf 9150620987438333214772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404841) (lf 15235334214) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375437) (lf 14765391920) (lf 3375437) (lf 3375437))) (node (node (lf 123156108083344) (lf 918829986595848220) (lf 123156108083344) (lf 123156108083344)) (node (lf 8707854109071898132676) (lf 1035951066443415636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735119) (lf 127552744914956) (lf 8523735119) (lf 8523735119)) (lf 3424633)) (node (node (lf 26941189349391) (lf 1144050653250650140) (lf 26941189349391) (lf 26941189349391)) (node (lf 12544182333624451366932) (lf 1022398488803180558) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852433461) (lf 990888684977258516) (lf 7852433461) (lf 7852433461)) (lf 125351036813317)))) (node (node (node (node (lf 1335431) (lf 95663149137925) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715618958) (lf 1116991671687872556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804653068439) (lf 1022431474555158548) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130775) (lf 104463940632598) (lf 16712130775) (lf 16712130775))) (node (node (lf 79174300680324) (lf 1144026463994478597) (lf 79174300680324) (lf 79174300680324)) (node (lf 8389107757) (lf 1116988373153251374) (lf 8389107757) (lf 8389107757)) (node (lf 827491) (lf 1022435873809694758) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 1044957170078908448) (lf 3195157) (lf 3195157))) (node (node (lf 1677910037) (lf 1035953267681312868) (lf 1677910037) (lf 1677910037)) (node (lf 7047159881) (lf 1135019264605585484) (lf 7047159881) (lf 7047159881)) (node (lf 811083) (lf 693632417335984140) (lf 811083) (lf 811083)) (node (lf 3277145) (lf 999913479639531588) (lf 3277145) (lf 3277145))) (node (node (lf 6912532515) (lf 1144013269854748700) (lf 6912532515) (lf 6912532515)) (node (lf 8781650092566125297862) (lf 8486529212276024311894) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225344864161882050265136) (lf 96766553096206) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 138547525812229))) (node (node (node (lf 1351813) (lf 1144009971319816197) (lf 1351813) (lf 1351813)) (node (lf 98968060313746) (lf 125351037141036) (lf 98968060313746) (lf 98968060313746)) (node (lf 136904298930377) (lf 16845553686) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521802424) (lf 1044957169407819798) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288473615) (lf 1135020364117164037) (lf 3288473615) (lf 3288473615)) (node (lf 12685090993) (lf 8412634130898297126964) (lf 12685090993) (lf 12685090993)) (node (lf 8707908163813707907236) (lf 16845766704) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408175) (lf 103365099356196) (lf 3408175) (lf 3408175))) (node (node (lf 14563877013) (lf 1135033558995271782) (lf 14563877013) (lf 14563877013)) (node (lf 13893214411) (lf 9298185946023162839116) (lf 13893214411) (lf 13893214411)) (node (lf 2056363) (lf 936833394284298252) (lf 2056363) (lf 2056363)) (node (lf 3506533) (lf 14899871824) (lf 3506533) (lf 3506533))) (node (node (lf 7046832169) (lf 1135020364117164060) (lf 7046832169) (lf 7046832169)) (node (lf 123709085573325) (lf 9372026978707803340900) (lf 123709085573325) (lf 123709085573325)) (node (lf 974931) (lf 5903633724897170210836) (lf 974931) (lf 974931)) (lf 8926167068))) (node (node (node (lf 598033) (lf 1035926879268028468) (lf 598033) (lf 598033)) (node (lf 9002857885867424759972) (lf 1135032458745249836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16913268957) (lf 1022407286104293408) (lf 16913268957) (lf 16913268957)) (node (lf 1139548161054703804) (lf 11812421680) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14027071633) (lf 131948912214021) (lf 14027071633) (lf 14027071633)) (node (lf 97926090784102505085681668) (lf 1144013269855010868) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 124809335242812) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391803) (lf 101166881374256) (lf 3391803) (lf 3391803))) (node (node (lf 1279055281468375052) (lf 112155286667292) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12249124497688531337228) (lf 9150666037728258162766) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175177933) (lf 7231970430594467725324) (lf 16175177933) (lf 16175177933)) (lf 3375473)) (node (node (lf 11745452195) (lf 1080987063388209180) (lf 11745452195) (lf 11745452195)) (node (lf 8855446076609772716176) (lf 124804905664524) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859763) (lf 999887088138846228) (lf 1859763) (lf 1859763)) (lf 139646432673799))) (node (node (node (lf 1646761) (lf 927853682484691020) (lf 1646761) (lf 1646761)) (node (lf 12416622745) (lf 7600977388355065577518) (lf 12416622745) (lf 12416622745)) (node (lf 193520556769360) (lf 1022420480512458788) (lf 193520556769360) (lf 193520556769360)) (node (lf 9408965512754617893054) (lf 15570518120) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 46732801187861) (lf 1080981565829988357) (lf 46732801187861) (lf 46732801187861)) (node (lf 127008023044291) (lf 9372026952319524274228) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835899561) (lf 124809469624400) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408207) (lf 12752191544) (lf 3408207) (lf 3408207))) (node (node (lf 12013838499) (lf 1008901980485435420) (lf 12013838499) (lf 12013838499)) (node (lf 8707854107422429315212) (lf 1144037459110920276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 7305586271203111387150) (lf 17114734831) (lf 17114734831)) (lf 3375485)) (node (node (lf 11142328842320922066958) (lf 95663149137964) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12544308436063486509076) (lf 1022420479036063758) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16980549861) (lf 990895282047123476) (lf 16980549861) (lf 16980549861)) (lf 126452897726508)))) (node (node (node (node (lf 1597579) (lf 963865986695086126) (lf 1597579) (lf 1597579)) (node (lf 62125695688749) (lf 112155823800364) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061472918) (lf 16845537300) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 999887088273063958) (lf 2039929) (lf 2039929))) (node (node (lf 1171471) (lf 113255335444485) (lf 1171471) (lf 1171471)) (node (lf 68723570810909) (lf 9298122879135705120814) (lf 68723570810909) (lf 68723570810909)) (node (lf 1859779) (lf 16845684774) (lf 1859779) (lf 1859779)) (node (lf 3490077) (lf 855775199671664676) (lf 3490077) (lf 3490077))) (node (node (lf 2214797333) (lf 1117018060839911524) (lf 2214797333) (lf 2214797333)) (node (lf 15638012103) (lf 8486466156383682871372) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 693635715870916620) (lf 1958125) (lf 1958125)) (node (lf 3440987) (lf 118760409858116) (lf 3440987) (lf 3440987))) (node (node (lf 1035920284480454790) (lf 1008918473160097820) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8781650092566125265038) (lf 9150621006130030886998) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057856721) (lf 1044939576684904462) (lf 132507057856721) (lf 132507057856721)) (lf 8925839388))) (node (node (node (lf 188423) (lf 927840488210939956) (lf 188423) (lf 188423)) (node (lf 31339638464533) (lf 139646433132588) (lf 31339638464533) (lf 31339638464533)) (node (lf 1117015867454570648) (lf 124806919045176) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2072827) (lf 792721505682587680) (lf 2072827) (lf 2072827))) (node (node (lf 5435957261) (lf 1144027563976278094) (lf 5435957261) (lf 5435957261)) (node (lf 104466222612656) (lf 9371864822732938641460) (lf 104466222612656) (lf 104466222612656)) (node (lf 57731273252903) (lf 1022431476971077688) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309873) (lf 1044939578161299492) (lf 3309873) (lf 3309873))) (node (node (lf 10403070090) (lf 1135039056419192944) (lf 10403070090) (lf 10403070090)) (node (lf 13893197963) (lf 9372026965513663807564) (lf 13893197963) (lf 13893197963)) (node (lf 7584194661) (lf 10335911948) (lf 7584194661) (lf 7584194661)) (node (lf 3424615) (lf 127557845188696) (lf 3424615) (lf 3424615))) (node (node (lf 12416524455) (lf 125351037141020) (lf 12416524455) (lf 12416524455)) (node (lf 123709085573265) (lf 9150666050922397696102) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056437) (lf 720660612706992148) (lf 2056437) (lf 2056437)) (lf 125353251864604))) (node (node (node (lf 1253511) (lf 1116991671687872517) (lf 1253511) (lf 1253511)) (node (lf 9002857885867424645268) (lf 1144040757645852716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123710025162959) (lf 1022420480244023328) (lf 123710025162959) (lf 123710025162959)) (node (lf 2089087) (lf 122058408411196) (lf 2089087) (lf 2089087))) (node (node (lf 1543675923) (lf 136347495596039) (lf 1543675923) (lf 1543675923)) (node (lf 918844288368394372) (lf 9150593965840568942644) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243913) (lf 124808529952848) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522875) (lf 882809992380973104) (lf 3522875) (lf 3522875))) (node (node (lf 19193315342) (lf 123151745122332) (lf 19193315342) (lf 19193315342)) (node (lf 121509793849485) (lf 1008923970718318676) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 936853185493598220) (lf 1957999) (lf 1957999)) (lf 3359091)) (node (node (lf 33538393350157) (lf 1117018059967332380) (lf 33538393350157) (lf 33538393350157)) (node (lf 712787) (lf 1130511268005314572) (lf 712787) (lf 712787)) (node (lf 8121131109) (lf 7231862348601457147924) (lf 8121131109) (lf 8121131109)) (lf 98964972404780))) (node (node (node (lf 9597722763) (lf 963882479369502796) (lf 9597722763) (lf 9597722763)) (node (lf 16711622809) (lf 8855355985369596788782) (lf 16711622809) (lf 16711622809)) (node (lf 123710025179345) (lf 1022424878559035428) (lf 123710025179345) (lf 123710025179345)) (node (lf 3482023) (lf 96767761055776) (lf 3482023) (lf 3482023))) (node (node (lf 810731505810817156) (lf 1135024762163740677) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8486466154191170060422) (lf 927853679062138956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063144) (lf 124809335472216) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342673) (lf 114361826410556) (lf 3342673) (lf 3342673))) (node (node (lf 1351717) (lf 1116988373152940060) (lf 1351717) (lf 1351717)) (node (lf 43435743043599) (lf 1135032458745249876) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 120956614983694) (lf 16040911055) (lf 16040911055)) (lf 3473789)) (node (node (lf 105015240155303) (lf 1080959575597105196) (lf 105015240155303) (lf 105015240155303)) (node (lf 12618104419557713788998) (lf 1044959917650018318) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523817079) (lf 1044939577087557652) (lf 8523817079) (lf 8523817079)) (lf 138546786959365))))))
set_option maxRecDepth 524288 in
private def p25352 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c3c387570b26135426b8aef0c3a1332178cfdd15f2157455e832f142e074c2ac8ae7092e155457a853d20d62bec17882f5158615941d3851d0b263fd43a542f58a7a3f7457c855515ea15645738497142e074c2ae8abd065e41ac57d83df05ee118c56f83ad1f990bc617b8fdd15f2157455e832f142e074c2ac8ae7092e155457a853d0a42147c43084d509ae2bbc30c84cf099a09541748ec71586118c1c682f105ea2b7c17083ad1e3612947614ec78aca0e9c28e904907010bde7ee8af90aba2af41978a1703a6156457384970aaa2bd429e85230a3e405426b8aef05ee2b6c8358afb0c3219ba17bcfdd15f2155457a855915ce405426b8aef09aa1574290851f10c2187426784cd04aa0bdc17982e11e42129476350159fba2be42ae8abd065e285c0e9855915ce125c2aa8af50a7a148c28f906915b640f457d8563202941a67ee8af90aba2af41978a1703a6156457384970aaa2bd429e906b20d22bea835c5630c123d5a834cfdd15f215542ac85230a3e19bc30c84fd1e89419e09e81c901b201e2832c6e30dbd3f767ee8a16a0c71b3c830c75d0e813f7683087870eee3f727e8c51d1fa21b6a830c6d520bf074c14b8288a0bb1b54141505b9f221dda7eec53d1fba192a7e6c99301223f32677c2eb19dd3f5e24c8fd6a0b3042c133505785d6130232bc5550cad415604882d506a9414e1dc839aa03b0c9403c474d8e3a1d3480e5051833207da827c331209b0f7c223504b881a0162369c76b0da541263a6877b0ded411e1ef84008d071a0c35750458aae16927b2c5631ec9410e2bd85a8a0831d3c28e503f8aee19ba81ec61b0cdd19ee33d8778a0770e9c2cc5013865e3d3a7b2d03120263d92816d02d0e19404e38d86610d0616bc80950398f0e1c6a81bc07100ea05ba81ac56f0ccd40ce2bb8674a0631e143c486830cf61ddc38e844b089214342d986449fd303a4089443f8ac63e8a21dc54f1fd1107e21d8075087d106620f85cb083140be2b88fa2a05b1dc43c5502b867e0cf401350299fc2409e30390258ad2198a811c499098940860e081bb0969407e24e84a10339407622385b90a39406e1a98fcd0dde16e480cc6830e96147280bc64d0a3a1ddc3c3874aa02b3d547d146818d021c8a809c7770c894016802871ca023404432287771efb1a0c38d87851ef94046198856f0b5e16cc3309009088d403e3bd871ca01b15042b18fef0cc1402e330900987a61c72803c023028140161e98fa28e7f1cfc3c55003893e128401350018c121982379c75d0de53ffe228855d0cb53ff62a283a7065a02441a94ffb8bca191a7fcc5950ef21dec3ac4ff79e961d5a7fac7870ead3fce2f286449fe30f7c08584049fdf0cbc3c4867b0e3a1e1434187770c8a16cc2234fed8ac6198a7f5c49b0bee156425a4fe98c963f9e3bb86830f0a19827f2ce010296358a7f1c21f0b313f867e387849fbf12647ab4fdd852e285a33fc4990dae1b6c33d867f0d6e1cf43a781f7098a0dfc28e46b98d721cfe3b8873e9fb707540f94fd983a2087c0f94f539ea614727ebc2eb09893f563a0875d0e1d3f0e3348fc303e53f4e28e87211fa31d743a74fcf87b60ffa7e6c44706a63f2e38d87870ddd3f2638d8fc78f0e1dda7e2c75d0d753f0e35d875d0f191a2e0cd8581033d10363aa868a84bf0b2c17e4255806e06ec0b9818e83ff09542e2825e81cf01240de81ff0335039607380e50bb1101e203840d0bb13efe01a813500f1131e263831f1f7d0e460b9818c859f0b3c1c8830105fe0e34165836e87230c6418d836e859f0e441674fbf80923efa7e0c049037e01e207fc0e301fd3efe0cf802505fd3ef618d838d07a93eee025831f00f13ee674d85911d213ede24e86410c32176204bc033012d1dce0dd804902e6067a342c1ff000701240de81a08003001c001800100b20bb434286e98ee61ba27dac6410c263eaa7d9c28b02be1a8e36b877b0d453ec67d682849f5f1a0c3bb864c9f5b1b5436e86830d021ddc3918449089616cc286864c9f57161415386709f5302840ae467d830a0a6c33e4fa78c7e15642fb86569f4b09f413f80789f47182c334450b8a1619343bb8fa18d061b543af82830a3216ea285c50b0a1e3e7e2dd82831f3b1d8c3b886d89f3703840824f999f1e3dea33ec2d50bd6024424b84ad0e6619f47cbc6b10de23e567b3851b06a93e4e036843c8ea31bd428e86810ea13e463c386d49f1f3db433147298f0e1ca21e9c67b0f110f361e6807107a53e3636b86dd0cf61a043c487230cc2144c2254f678aa23d9a7c5c5711f1307547c3c6671f0b3db41434f61892e17b42a58f609f07157422a4f81893612ca7bfc21b03c53df62b783310cc216dc2234f7b852a3de60e982869eef09e412c4f75864618ca32cc63f0cb13dce3bb86830f0a3dba7b8c5e90a9e0a743234f6f8c1619927b4cf690d061ddc32485af0cca0a147b6c7891ed71dec36b4f698daa0a127b3c09103d13d9633286670b6e144c2274f638c7e195a7b0c18509593d7e14682849ebb1c6c38e86830cf61ddc3c486450a1219827adc1d505153d66197844a9eaf198c7aac51d0f123d4e3bd874c9ea317742a686469e9f0f742234f4d85960c642f982e29e971e1c3c24f4981220552167c2cf06053d1e19682eb070113fe0ea81d3140113f627e807709fd) (q (ReplayFast.packedGroup 6 0x8642a385e507420ece3f5887b11d2234c14b81d30ad20cbc80b43a18bca19041168899110e1f8c303829707ba142a116c5e50a8e00d401980370072125c2e985bf05aa129c5ef8c1319021ccc3b8877d0c9a0a340f0824104ba1f7a10cc497129e24d444a86070ad21524197880103a63d5a0bec76b0d120162084c3b301ab3c8402c4003904216fc49387f709f614ac10c85a910aa04241d084ed09aa128c2e985cf0a6e162406a8631046201e409881370b8e08ac0c9822d000605f22e3c5e50a8e125c12d825902fe0a3425486470e661dc43be422d986e332c0ce822c81ab33f42df85c701aa31c4061861f0c6e341c189812708ea0ecc37e876b0e2a10c421783f9121a0bfc01182cb19ce0fac60f8135020124361fc86410a6a14ac67883fb186e343c097807901960e6c238482186f61fdc10c83a10a5616a449386410b8e16fc1188ac31f4a18dc21a8439121903564b080d50c6d1c7621c807881ab04e406a43a18a5614d4022804b07360e84318871d14ae20823b0c77b0ec216ea52bccfd19e20df460148218ba2011c02585c7083a229c68383fb19e11c760238c3684331fdc493871d0b8e16fc10c86370b463e946838cb70ba2171c29b852b008e0114024804b186e300c64f821319e210740f883fb10411a5e3ba869690d30a4c50d47858d5205a210cc2190e3b0f2c82442198c6213ec10c847f1006011c619871d04c2331238ec0491931086680a83b904320e860248047199630dc116c261193d08663208079086a2432084c7f709da13ec26a8855124e14ac10c85a90212171c2df86370a5614dc320822d1006338c29a871d0f0a084c0cf8025003a00841d0814910d1240e098810c8f0b171c2df863710061904066820d00f210d4098846b198a30cc1308c988e3b171c2df86370a5614dc320822d0e3a240c3c2838f1a1d1e1606680ac8e3b10845578aa70ad2181c33487850f121e1c3bd87010e3a2a642f583dd07da111c16a833115060ee454649038a5614dc320822d0342327c60181f1196d0e8640183c100f210d423582ff074121a6320846d189d200e21c86d7879601e2116c497008a01244a88937042615a430388350332240c26141098fee18c429582190b5213b427d84d510aa249c13c827f0946064c084880318f221a2084c4a30326125c32085d10b8e01e41e583c114ae0c0436b810914ba31e457e822d15e1297652e822d14cd295e52b81090daf09a43208bb318f22bf457886070dad31e6147818518f20aac63e46d783a6190413286cb0da21dec37186d70f220a0c147902515f92ece52e8a670c1615a45aac66904ca1e2c366c7710d99295e32085d10b8e295a574c5ed0ec71dc43b185ba94af10744864a118ed61c5210cc7f710aa249c2e385bf14ae18dc13f8218845b181c2b4822d0839240e39f86689177181c2b4839b045b0ba4334873f0981086627d84ed0b8e16fc31b8ae90b46135424b85d10a6a14ac508822d043201e47dd8203008e24dc20e839b0ad2181c45d8902942313b42e385bf0c6e0ac45618003126e284441a4b37a0c21b6a574c64112a209fc5614adb8c1a0ffc7ea84c094af342c82c48bb8cd22b6c45d46918eea1a424b0c13b01ab035403c47f790aa249c2e785c70a5616fc2d385a50c6a41a40e480d90fee258403c8fc10096133c52b89368fef1fdc4b0c0370072344c64484a519cd216614b82930fbd1fde06c85bf0b8e18d40e490690b9e14ac03c8fc1002e012c2678279056e0ac44b08a5710b21fdc0c282931d61295e6898c9f097e33c2508c1991919215649385cf0b8e14ac2df906b10aa13c42d385a5096618d425a81c901b200e403c801712c3072413c818a90ab249c295896110aa072427d85a6924f171c29585bf09f21694193863290ab25848358fdd124e41b466e823110a9249e4b0906b1fba14ac2d485a709da249c66e82790526284242ac27910aa3e94149885090ab0a4c42a4927874619045de8925124e2ecc03c82790ad20f041e38ae916aa2cdc52b8193066215440e9828f18f2406c0ee8ca4a0df035c03c4961a0d63f742e385bf0c6a13ec27c8960a0db24944938ac292c333744b0828f0526295a4b0c5d30a5616fc5088259006a25844938079158616a406b82c692c30a5c14c8960a0d73f742e985c70b7e41a42788cdd04fe18dc665813704b2307c11e8a1195d20a5c50850698b8e16fc319813d0c693f762df85c71fba18d427c863720d241ac2199058a0d710f4685cd0b08f2343a834c5bf0b8e3f7431b843920b3115c6855049878e40562298d0a921b119c687490b9216243403c4ff59ed61b2a7eec279054910362188059081a1c5a790cf210d113f361da87151e431dac37e4f1b856e169a10cc5370a563f0403c804504311aae3b586aa95bf24ac496807895b71e3483090568e4704f403c41458c120f7c22487230e5a1b743c782870a2a19a20a1c1450036050a561c231045e01e23a5cf4f0bce1434322444f850e1c6c22747298516112438dc6df0dc61c92386c6410c3215f433843d38e521c6a17bc61120b10bd63b8870c85e33f7457c8a1703a6157455e855515ea14f419782f705e22b6c17a8ac308ca2bec2b18fa307a61d3217ac2f115b63f7457c855d157a0cbc50b81d30ab22b9c24b855515ea14f4290851f0aca0e9c763851d05d2) (ReplayFast.packedGroup 6 0x12b233ec5510cf9240e023890299131904644443b8c8210ea29bc49d0a6d332e1dc8cca8a6b155c29a4c4f8aae313a001c63f00053eee32090328caf18fc32b4faf8c8240fa7d6c64120791a2e024868a9f57034404b4f9d8936408212fc04b04bd3e6e0238fe89eaf18fc7ff4f4d8ade40021c8c1bb0721131e0e084c681ff00d407f4f218102025a76ac6411f55066e024819a833b01240ce419f8092067a0d1c04903450bfe02582fe8607012c18142fd80960bf217dc04b05f50c0602583008ce7190433946718c8219c233ac6410ce919be320866e8cef190433b41a1809206820c6c0370319026e019809a820b00d40824101806a0402055c045015502be02280ae89a712742694eb1806a3e6a087c047021d044e02381128223011c08840ad808a02b2053c045014d02a602280a8813300cc04c409d80660272081c03502050436023810c820f00d408344b5893612d225cc49b0971134624e84d0899f127426744cd893a13320c5c0370315064e01b8192831f00dc0c74191806e0642170c03905c10b7e01c82de85cb00e417242e380720b8a173c03905cd12de24d84b68977126c25d465d8c7e197232dc63f0cb5195631f8654871701141c542198aa60862756c049203d352601c8f4c83bf0a5c7d6828683b7077c0ed8d489d43029c044808b0a751de63bd87790c8d3906313876d1c4b1dec3bc86449c43066426e8ed49c130bfc24f82d10bb138161c4847b079d361e2b484c2871703341c5808b015135ce02280490425344e2f984f10c65343e2a5818503c518f631e8d0b80961062334c56d0c0e19a2683c32d074a0e12259c5f31eea12ca31ec6170832106c16882fc8c7718ec2de863c8e3b10dc38e4cfd829634ea678c131025e18da673c4350839332e2bc8337073932367048d7306fa381263ec013002a050229ac579077216a21e0c579078216a21ddc57909f20eec2d2422d806e00d4116853510b30a3442c867f84f207fa29ac535074213b47da822d0072086433f86d5122a24ac486c1d30e2b0a1c36fc6df0dc61c5233fc03904321fd43f888070bca19fa3a0c54f19c51b562a785e519c519fe8148039043232343f84535845a00e410c803500b6003c01b80690cfe17d413c853503fe17340cd828d0c6a304c26a86bb0a9e074c14186d50db61e1c3ae87770e8224347fd8824921b3fec48a874d893215b43078cca8d771fd43ee84990ada183c0cc81d50e9919fe11688590072086402d800f00d2066c609890d101a214442b84970a8e075414181990c1e15b436d867f0eba20fc35d87410af207cc63e84c2921b08b442c890d0a9e17a4671c1d3124d332e0cc84c2983f066460f4cc5843616b2341c6830da924362f4803904321f743f88c330a8e243265bc6b903e532962b8860b1fcd327e24b872f0d8212a412284d504d218d264cc5e5191b151c3234c13893a304a644c6130875320652b8dc498fb135410d85a698f33ab471082611d3931c636286b38eba1aca627c03300720f0c1bc4c3786623d3a619c1d50505307e08582eb1c49304e27686150a6d2fb610d81f297bf061475b4bb38af20ef42d44af189da2a9e2ba85a695070f7c2244a5d9f8e417237dc75d0df5295e7208961829634ca493c283121b3ebc36a4535806a00dc29a48559f1e0a1a3fbc2370bb11c563c89026845b08b427689350e2a20047da894f0c0e15a43fb482183a60a3c14347f79f6a253c7cc87ce8e9f091439ac7350eba1b1238ac71500d2016c11684ed001e06744198935006e066475146b18e661dc43584715845a13b449a88330ada135401c8219124a125c01a80370e9e219c13c81ff051a183c0cc88010986074438a474f80720864492818510011d362618715966e0a0a344cfc50db519367ce85ba8b9f117c24945c7830a31da116c22d006e321c11680390432249467284a51a2116fe0d38c9a898b15e41de85a4887715dc338437f8f0e4172116c37f0bea219c2de80390432249424b80650016016c007803700d2000c1d08833033614dc49a81990c1e15b405385bf129e19a43c6875d0d761d0421d84c50b4e0ba4400857903a2152c0c2822d117116fe01b85770b4e19c41568801051e061474e45378aea133a1bfc00306fe253c30985770c6a169c1588670887715a410d83a1106620040cc81d103e50dfe01c8219124a0dfc45c85790b4a0e8c1dc88950a92238c16a832f1e9e3f2c1a643b38c2e10cc319437f86fe0e862bd822b0b4d0dfe01c8219124a016c007806910020dfc49a86150aea066c267437f8a96002c1bd805b00ca02ac419800f00d212f40ce837f00d600441bd805b097a0bf430381d10ade00cc01b8199045a3f0c0ed81dd1a950dfe303854b106607442b7828d033219fc143422d8c0e15bc0cc8d871d420dfc7ef4219893617cc27884b28007000c3fb84ed10aa190410c85a3045a0ee41d083b30876201a29ac27904b50ece2a3843b20221f9a1d0c94f126a200445c81d30c0e15a42a583310e9a1dec3c48668845b13b424b864107421524116894f126a200419781d30ad214743a7875d0e420cbc7a788e2845b152426a84970c82179411683b2887700cc01b843a8a571d7439a443b996e32240ee8bec8743226444388950fc6181c2b4829708750866001803300721fdc27684d510aa125c320853506e6))) (q (q (ReplayFast.packedGroup 6 0x2e3a897c57f0c3a0be42664bb197622e3c57b8bcb07ba10a41f8912d81ee27aa88fc1850bda12a284ed11f08be4272895cf6b0515436e1498c3296b32d6488f8465213b436c2244b5996b21c948328f5b050a0a2c14681d31f4e27fc7da8ed50b7a186c7b1855d144e29145298a61213a28ea894c6010ec5449e2fc82a31ec52e2e5c5912587ba1122891c2d5095944861988573070d447e224844b07ba0cc45a5511d83320bda815d02b0a75446e1498fb0a23310cc87f4f9d8be63e7288bc517088d1c0e381870aa22b2d64889c1431ce944463098672a21301fc01350c18b0a4302868c54f0c892d668688b5922122f345d1cba3221f0f7c54186810f1e3e8c28a8728a21b1e2c7d15109a1a22d6481891088d1717cc34550318c1640c2885c61521f544265d283df13d61124883c72520ca43a287fc61721f5424e2f4909296b3115c22f90d121fe2f345ac9105a06a0cc43c4900f089543fe22b845f21a243fc4d9910385323ec287fc33108961c9434090650f1e40d487489eaa1a3115c230846321a22e8c5ac810b0c220f7c19884470e3e1b3417a840505d20bac5e086190afa134c0ca8266a1c7184c87d50d1a1a243fc87190db21bd44060858425208d43fe3088605174143467da90db21a143f62a6906ca1a31124392906521d2434287dc5f504f218da87cc60f0c222e7287bc7250d0241943c7828b0a2a3e8a802c7290892145480250f587ba182c2f790f3a1e6111c2898517211543ce305871f0d021d8c3c785111f45418e30781990e9a418c13150f18c1642ca877c4990c1e1d8a818d0310cc92b6e2b98adaa1db135426750eb8516146c22550e985320a12873c29f0bd21922872c0a10ae607d2871c5dd0bce2e2a683c0a10ae6341a84fd09f0801438638d844aa1bf1ca422490898a32422286ec1d507ba1ca27bbc5f51eed436e1ef83dd16c943660858611208d435e19880a10ae60e1286ac1310221434e198844aa1a3273c4be90cf87be43360ea8728a1971b242dd50c9837e0682863c06f00e605ba862c13902de01bc14050c380da0f5a860c2a70ced0ec62ad82e281ab03541d84e259c4a1e227f9c5471fe542fe0418096a1670f748594f9d8c2a3e7285ec69f02a942ee16682dea17318642be866e9fcf0f7c30485dd1ebb3d74223850d0a263f9c32250b78bde1d8a859c5e70e963d742238789216542d613c8634a05b40b420050b38a261982858c7210a56129a854c4d50c653e7627584d1899a134428f85811f3a42a40cd50af9fc2191a856c5f10c2a13ac2ac8fa71f9612d4151827d02ee062a855c0f7053e0fd432387090f011a2e30a84eb0c6618d4210827d07fe0ba426684d10a3e1a2c854c1730969429e14990a2a14b0b2c17d50a38c8e416c14250a1a072111a84fc7110ea542762ef83df084a421a82ec45120b9426e38f8446a13315f430c84d3099a07042835097854e1c3284ac1c10335424e14f8646a1233f4c7ee508f85ae1b8402c508d8ab217dc32a44b389ea12ca16ec55b05ba3e02845c6630ec21e22844c6810ea541a62ac9068a10f0b547e05085810e029a841c5f11f960cac31b5081839a140283fc33107be1cf4807844ca0fb403c7a7507b842a085c0eb819ea0f30ffc83bc2f50e3d3e3e7c78284a0eb06143c35073810e02ba838c0e502051afe74d8e930c4a3a0a111c6870d7e088a763c5491d8d3f067e09012a0db3f24323506b8a9e191a3a5d00f0cf61d2a834c5f71f0141762ae8654a0b3021c0545057890e18ea824c3b7066e0e5a820c5850453184c33742278452089c03c503f884218ea81ec5851f5940ce15390298b0a19d2810c1431cd93d260b18f48a03f1c2439b501b88aa195280ac61b1da91d961d28764a0233f243224fff819a02b27fdc6fb0e413fbe2ae8f629fd3160c7d64f3d884e3cf27efc42908ed3f761ef8fd9865e111a7eac58308c619ba7e5c5f10c693f1e0e585009f870cc42234fc187da3da6382871e844b1a1c35f82249e8f13542534ec785aa129a750c1c3031538160ac8e989b0f184c673c5830cdd1be637c82f507fd327e06580ac95b707443ad43998a5a0e624b0c2cb05fd200e197875a8f0f17b464f477b865a3b1a0efc1d303bd1dd60228ea08ee3126456d476f8792200a259c49b09651dae30690568ed315047f742cf80960b3a3b3c2991ed11d962b58f468ebf0d64702475d8932361a3aac14d12c11d1630b8ce68e77159c7ec44a7892e129a07cc02d01f1130624c84c0830f00bc0c342d980620b6216bc03105ad02560158094812700ac04940fd805a03f2051c03d014503ee01680fa85df010c17742ed80860bb2261c49909851c0e3bd87028e631dec398468d8f0e1a32396c7870e751b8e3aa874480131dac00446998ed61a62368c6e30da11b2637186c88d6b1b8c35a46a78dc61a9a350c6e30d411c4639687108e131cb438446f58e5a1bd2352c72d0d491a7e396869e8eb71d7482047498eba1d6a399c7710edd1b0e3b886c28e0b1dc438246e78ee21cca370c6e10dcd1d1e37087488e331b8438c46ff8dc21bfa376c6e10dd91c9e39387468d7f1c9c35f46e58eea1b922ddc7690b751d4e3b385ba8d1f1d942dd468d8ebe16ea28ec7530a39016634780588d0f1a3402c46798d0e0162004c679001112a624b84a88957125c25544ad892e) (ReplayFast.packedGroup 6 0x10460208d93008636a46018c0111e604c4208831d021e008c8b784cb05fd23ce47980431b52248620a8db291e701046c980431b5223cc2658c01180645bc08948f39b5e01046c980431b5225846d391ad0ee6131c6c684b91b6a129446788f3084a24828d6c4c7235a04bc31d51ad821e131c010863b235706fc0cf51a982e6062a1ffc3df07fd469e0c78255038e133a84ac4d3212a13322d0c4bb038e3e02253c5df094d16762d0859d0a754696249816b02da468427c91a38b560af431d51a19f4a01e427d863aa317043420c514d8aea13b42d24f5d8c120f7c7ae50fda1fa3f72857d0af0cc13f7e1ef8fde8b5b2b0c2d5c5ad0a3e16aa858c557078616923b5c4990ed542862f886569fbf19147e48fc287a70f4c7ef4e1f8662150432287772072112a662c10b1c3d25be09781108f0b05f43c2468f89c2189a327c68f0bee25e44b9864f1eae25bc16a85490be225fc8c584970bf225b48c083dd198a12b47a2c68d0e5d33160c289528c9f1a3c2fb8979092e17c44bf85f912da25cc8c0828d0c9e462c4a9854b03a60614662872f0d5e12a40f184d509c2136410d897d154e25ea662d1810d8b0f74346468fa14225fc8c0905d12de462c8a6897d0aaa3d8c4b9828d07ba0cbc7a284d5054625b44a9868f03a642c44bc8f8105a61b142a886f30d660d340f183a319891a3e26a9181092e152416a84d90d1e25ec3798575233f0d341d185a4a16305fc0c284b512f13d1682e896f229a25f42aa8655065e25cc1ee90a112fe462c8c090b112f23d1423d84470e3e467c7e0c4e90aea16927a2d05d12de45344be8973216225e419783dd088e1a043c78fc112ea46744c18f45204e13a44bd4fc1a0ba25bc8a6897d0aaa0cbc4b983dd214225fc8588979088e1c7c8c59181084a3f041698f8109d2467e4bd84990ec542c619783dd2302152416a90b0a33b15dc7d6514da14225fc82e896f2302150c8a68fa712f213844b9919b85aa0f7419790b0a29b41744b78543214225fc8c0828d229a15644a9897909c2074c151896d030a12a48c9c37f0e5d462e300919b12f54536146905d214225fc8c5914d09c225e47c084b502fe254c169896f065e25cc1ee81d32326150c37986b3069a16440f146c58d8a1c1c122862507d945368a68952a337180c2ff89751306466623090b8a29b428482e896f0a8625cc1ee832f233225ec8a69192a333254c4bf86012302074c24c85610eb61a3a8c5d05d12de0cbc4b983dd2316464e3908446a317135482e896f065e464c4bd8953229b1d2414681d323160cbc2a18593074e25c48cb914d1305462e2b1918aa32f118c85c518b930615948c590b8a327150c8cb50a1a0ba25bc4b983dd065e42848c982d305aa25e410c8f81088e25f427587210a8625ec8cbc4990ac245f43ad5193a0ba25bc8c9855112a5464e4b9905d12de464c4be832f07ba46042238fc10e421c7c210852b232e1854877897aa32f460468986331e8e25e28c9d05d12de0cbc4b983dd088e1c8434086f30f1e0d341d3919312e146562318d86a32746542319192a32b361c8c9c43f1305428682e896f065e25cc1ee91810a7a15642aa897912fa0b54850861512f6135c858d0b1088d463e2958720a14325cc82e896f0ab225e416a89530a7a0cbc1ee9181231e25b40c284ad21421cba8c8c6f50e6d463e2ac897905aa0f748c090fb08423f027bac2e7064a3dd28c6c1c7032546068c089790bd625ca8c5c46312e146260858e1aa30f074c39451858b5e16cc2ed86cd05ea0994200918384d2108431b5181a30646044b65183a30626042ac9183224e26028c1c5e712e546062f78972a2ff1574893517d83a6254a8bdc5cd04ad129e27084a6a2f3150432251778bd219127fbcff70b2545d62f386448e871d340cc86d18e861b44133517389f608b403c5171821e45be07680eb0bb145b603f80c7012d45ae28f852d06e50de61bc852506e145a61b6835f0a75459e09781bf0501167e19483d70b3e166c29d40fb829603ea1cfc5fb09750e661cc839ea2cb03641eb516381a60f528b0c51f0a5a0dd27fcc5411ff1457e185817c86cf17e432e435b86b60d9c29d515d803201e28add0610d1d456625782e281bf037c07d51578376066a8aac411021d454e0718100a2a318c4140408181020262051c07d0145453e03f80c7015145362b18f8f0b6a158c8a5cfd1050945260e1818e9ff33fe4322501d807240721ffc603084e0ffa73ec0b7016a39f26c1c0c30172360a393c31319f11a1e343872709cd2bee8a48afb0bde2e4a8a4c5e10bc62b5a855c5e92155258618c8960a28f3e0416e8960a28b07547d486a3050d450e09b8106a28304ec21e807102dd44fe1be8404a27b0f6c1f8513b819e027289cc12d022144de063809ca26b15c43315131854241ae2f3906aa24715248914355865e0d5288ad0390d3542a62f88632a13b07448724bb1884242a25acc17f05a612ea52bcb59222a2ec423e8451213a1c8438f87250de61c1483290f702862e3c59f89eb07ba0cbc52b828d2269295e7d38bb70bd6152416a83f506aa02340a88a5697632ec489884550892112c2ae85b707ba144c89389c315a20a447c74bb18e4a419422a855d224e3d7c5d851359ef2298a5d8c4550aba1c7c3828f630bb617c487b8bb0a2670a441425131a24a)) (q (ReplayFast.packedGroup 6 0x350e6a181511bad40ee09a915286d7159481d435d86ba0dac29d409981060262932c0d10139498e28f852d06dd466e2f5853f09c2466a930c4eb0c2a133a0c4c189004d49562d0925505bd401e00f9006a4bf020c7d5525d80b21bfc1d743198be613ac7ce82cb896a12e418c82cb0ab60b7a92dc1370205496626b8bc8a4af13745da512da25a2bda92ac5a100ee0c940c584b4a4a715140f352518ad60bac83f9022a49f0f743b045a1897616840c54ccb8aae15e419b8ccb072e45b412a8372a49b0cbc8a541ad88a206b2367c1d50332098c0f98fc50d9d45ee2de917a92df25bc088812b04b1492e1ef864d050940f6230903ca493271458a80911479491e10d85aa85a300941689226a48b0a6414b895aa487177c2f28b90996f066465b922ea483155421d85bd1ec548fe3098670a47b13643a646678cce199428a85130b6e113a91dcca51ee148e600e8021028148de2de86708e6314fc26b8731245d48d614e81d1043e3dc4919cd0f0d6a1e0a36bc3c90dad48c68bb905b21b548be26b874ca45b0cc45a44ae589c22b928b9c4f922e522ee24c88ba9c4b1504712515d80724572704c04b1c111dee2a1877a9e5317fc79447438c1e1d0a8a3c55b228d44063089100a10f17ac84352278afa489a170c32105c13fd60238ff481f7047c07d522b864611028efc13b23bd456623f9158a2a307348a851a9891646a2253c53f094d1dae2b5876a9f83154c7e040a38166028a914c1c3031939f605c8e7c9b0703146c1475d8c0e1d720c3c0c7030d094e01e825284ab0c6412a50a586463522291c3192149000e291800284bf0c6412f4391806e0e42913c61921293d5624c8f55204d38967128fa2a44b182c5bb52238c263eba279c4f305b948868f484cca43b1434287921d16da28d42a7854516ea2dc42fb8657051a486a90fc299137948762a58a34a437112c90cc71b0511485e805844a8a13142428788548e47072439152158ec21b2c13151f985be47e4171521381a6027232ec327088106b62ae865c830f01fc8a78587014d05c60d684a502e2061a908c5f30969483e066838f20b145761e183cb22ba0b7a790c0d11e41483600c82e285c300e4069836300f20064170515783e2254a0b9c17322ad482e1c780cd079d48262bc833720df155c29d4ff5825a41ba133c2671fea0a0a903c61b087507f60fe920581961dd2901c32d069916162f8905c8a5f0c6c17e42178c82161433785c90a75083e10b852f041d480624c856120310ec61d8837486e30dc41ba855b04a947fe3bf852b09593cbe1d580a11b553ca62ee90ae9b5b36b4797837d1e5147f62ba84cca3f70bac26b877081bf045c06f504ba0961c5c217407d80fa02cc04951f98ab612d28fbc31d00f147d602187848413082429d46e582761b928f9c01b012d454609e9150a3e30c9417151ef86d202628f6c13d0c620cac22051eb819e025a8f4c2cb06320b7a8f3c323087919de30d84650ced479627885530b4d478e18e82faa3c3160c33a51df864e122c22151dd81c63e4a8afc04322bd476e006801500f147660bb8236a3af002c0098078a3ab039408051d380da01c422251a9864e035c1e740838106021429d5159864e04c4207843c8dd70c948ac41bb837646a2372c033019e01e216bc30705920bb416b86e50dd519de2c186769fd311947f442078aa613120fec1fd040e14ea8e8c47d02dd473e20980ed021d3e4e09b81009a3f01c47c947558eaa347a398c4a90e621cf2801c087200547366248475188d47166038c75197209046064c85816a2fea572c4dd16f12b8e24d849d15c62b9c26e8ae48b7f47142df8c84a397049c08f8c18a393031c03f80a6a293126c2509148a38f031405b8bfa95eb0c8c17140e1825603840804aef95ea2bba603d1c7181e08ec60351c7847a08fc63b51c5836606b46394c7f806200bc63f51c39882053460251c18176030c5f151bf86d20b928dcc14d237109461288852a37b17047b151bb99f211d468151b9829e2f4a601c31d1805340667b84751a0146de60c8475182d46d62d19080a3671b6c14451b18266041a8d7c153235b1a7c36e4b8596fa135c5c24af589ae2bd2429c49b0942214a8d3cf910d81459e00d809898c712946314c2d808600fc6165155818208926d7c5c90baa127424f841d08360e3417e4d059a2234143128cc89b531274250819e9b4f0a246c6c51b089935e624d84a1038e063a6bacce507d634126a4c49b093e0b8a601c49d093e102c17f47ab8f521eac03c47a58f461e9403c49219a0a33ec23a8c6e91e70d8419082e091bf098461148cf826a041a431c49b093a018c030850090a707140c744cb8bda129412244c98936127403a80730a01131e3929065050912c62b185ff0cc5094e01f82531af1085628f852704291046098915484ab0b2c1714253808636a4490825300ea0442129c2551b5e010c6d480411b26131c6da81130822010c6d480230042038417f8d75099212c42fd82e31b4e0fac46f88cf0c4a12946cc82531b1912c620880411b26459c6cc862511be218c1f5823f1b4e363425882e28993010c6d480411b2613242de85f51a9217cc8d38da71b1a0fac25288ce84ab010c6d480411b26131c6da841102620c74087844101c217d46a4862f0be635d46d38d9904aa363411f84a510a5) (ReplayFast.packedGroup 6 0x43430b916e9d2717c432a4e8f9d1e3a4c1f58dd8a6c73b1c16a92849f2f02442a88f968cc33dc414e81850cc21df29a4c55726914d867f581bb099d4b3e24d92ce8723175c1c846498bce192216cc31105b10b6e2ad82daa24717ac89152a78aae4a9a763c5eb1d8d490e2f59242a23f152c88f535f8aaa449a9aec06f0a0d1d3e2a5911f030a1d3a9adc5570b4d4d6626c8bb6a4070b5482183a10746135490191911d8d341e37d8d06a6af0a4414a8a1a966f30cc59b92d6a5df4bbc61953558a3e4d4e2308faca4170ca490542f38aa613a4179535183a6299a9a7c5bd1f5d0bce30e8575225e169c2d284cd04620bcc1e7534d864e0f3a91bc5570aee0f0c7ab905d0b520ab491b517d83aa45f2950c619254142c61e1837506f2458419c91f121614d2e29a84689f53058c351cf5b0d463ea29a4c3c30b514d1e38f87250ec6419494b534587720e5a9a1c28f14cd0b2e0b982caa6830a4c4aa533f83860b1a99ec21b03cd4cee2fc905c86cf15741b344b58ab212d299cc4e9096d3d9e3418f66a66f01b41e750a38532428a1b3c2a306cd1d461968750a66b181486f53338ab2449a998c1d324f14cbe36c8288a5b3066496c923ca33b11848ce436b8a860daa6c6cf6b201e3632996c42716d14cae2bc839aa653158c2c94a2b8a8628aa98ec56f1bad491698e92ed248940ae2bc902aa64f14b41bb532596b23d9a3adc1d30a8a1d6a90bc6051f1a485a991c1d305154c8698b86d88d1f177c34752c3852a26327e1cfc32585485e14585150a36485a98fc45f09193db67b68a15052225927b6c28f052a2642333cf6d0ccd4c2e1e1930aa63b18142ee8508a63716e422652e78af24b9a98cc55507414c4e0e99312a62f0f743b1530d83a64c347bd5315a61204f424753138ac63e1a85ed0bd0db94c461488a72a61f01bc0368280a61b1a0c0f3530b8aae410a984c48f0cba1242983c3c30b554c1624c915b0e994c0e11582a8a13b087c84e53018142448297fc26f04c94bf61ee8605084a41da0c4c5530bf60622929c1d5052a024410f82830d06494a7c1c2a30bf2449c7c18658a0a33f1482852f99f2230ca284c50925f1091e07b8291048d4bee1ed8762a5f342bc28a8926a56b187495a52f781d6044a95ed10105ea4af2330c6c30489106620c8660a5eb4b0489852158932066490a524f80da08ca28bd00f07ba113428b924e827304e40b752f39f0247a426852eb8c0a4baa879c3dd21e54bc60e98f86a5df066436c86cd04c54bb62ff92eb8bc24b5296dc0f70d1a4b6a974c5550bee4882973c3b920894b9659b874c8a170a6428552e38742083e10781c120f54b8614e90aea5bf0ca41e74e258ac6389296ec1d5203136366c6828aa5b71b0412350778216411c83b84489baf0cb46eb52b18ade4ac433152d98d7207da96bc19909854b561ee90dea0032a0c8049000a5a7158c80052d1845614d2665c3b919954b3e24e84fd1a214b3629f821f223e1ac63588d0e8e6b061488f873504954b2e0e981850512469c12552c981220b542a5852b0de61acc763835703ce1354923c3a3248d410e1159042a35b46b40ab48558ae2075442a444787e23da422352c78aaa196a93bcf910e5d41ae93b8f5aa03315cc1969018a0bf0a5c82f906aa51f0cc4947475387ba03dc2f082910ea6113428d85171f3d4b161ee9004a58715bc3304bab89c22eaa3a9c5e10e3e1c9434087050d8641941f882470512188428c87528c930a6432452c19f92449295fc53f0eb50e462e0849b0722095a95ec78b1edd4aee0488d52a573484c93285a8a56f155432a505fa0b6417a0c4c4b50311093612685d884bb00dc01a825ca56b0be484a52218aea4882805d00b2025488627492211f014ace052820ea33f152416a832f0aee155480987210a561bcc76384d5233d4ac68048c36a22f403c88b529d87724a749344fc3a0123f0a20cd00922490f8e20d841907c60bf2957c5f709754ab674a8e0f029635aa808d011186d49a62ab83b924d14aae38d9124a553029c1cd52a787724a9619b8372a547054469643d387560f4c61b52a18afa1332173c32305cd1d463a892028e571d2439544b5807200dc25d4189831212d2843c3dd210d4a7e24c856b06621d6a894c49922514a768b6839aa537020c04d450b8bce142a94cc5e707b649d294bc5190505142e1ed850aa52b01d41e842d9894a0b6289fc5f30b41057e0858611227e057a718c4d71c614a4e07b886ca5231854266528f8ae61d6a285c6110a15369e7c8903907ba369a024c0490096134a946c1990e75130e2b084dd0c02130a945c02d00620fd2944c55b096d49d624c9274a2cf01b48b3528781ca04123fbc023004a1fda363c7090d8d162e80f84ac869b0b542f58497065e150c29586f30eb63b1c2c5834c8e231c4436e5285a3220d52941c7090ea54a0624c856b0eb549fe81c901285b7009416d85a0a4fb146c144527ba0723e446d346a18d42054a88ad013222a055a93cd219202549de93886d9089a145c3b152758c1a1d8a876c6db1f8a1d240f98595032a43b2939c57d0c32133a938c71f0e4a1d8c8328519051549be19182dea4db41fc3b54fd3865e3f4a935c32f089d12d61cf84b5064a0b7a934c33706e90f9e1f3868c83cf02442a881e69fa73f4c8095267884a2ea26ebc5510eb5)))) (q (q (ReplayFast.packedGroup 6 0x4bac5a0410982124ee4533829912d5042663f8c5f19aa334c63b8c8b19a2049c0618041034e016408486ff06fa0ed45fb916d17b94ee614b829513e14ede35a81e8a76b447c93b882090e3091443853b381a24ec68eb8096a75f201c4058f00987330e40a58c04a75b072c4ec539f893612749cf8a58a75714a429082b70b514ea629485211e354e6e434939b15f921a614b8868999f126c24e81cd27512f765ee8ccf0692334a9d4c3250a0535d6298852106e633ec5f58ce5275230766ba8c1ca7530d2458c4bf198422fc40ac8c38a74f07040ce53a5837a3ab29d1cca118ea07745ed53a1893a1284117822b0339323e63984a5191d4e7e53284d914bd252e49d84d91295318e5c484d91725315e6318c56a4b349645de539da736299c1478c76a7372ef40c28a66a733126c24e9398990708fc641539995d6135c5794ca998160fac6545397990e32d40ee8beaa72b321c664823f18394e4e0e08eaca723126c24e807100de14029c6c49d093e4e3292bc49d24ae138426b8bc6a4af126c24e925717754e3e24d84a124514e0e0c28a6298e3061464342458bda074c0c28d0f18e209129bdc49d093613f42e485c1058e4d1631b832b1f8d400e07490029d6b08f411f8eb4a5f70c9c1ea5053a0a61b52949d2930fa944b68968b8ea59b0744966529186522762854c433215147de5c78b9309c22e0285ec4610ce5414e9758b76a0a34bac36a4ec381ee06146f14d679dd63b0c0ee8d669f5b1f3c14d88669e570a7415087aa9e0313e427d8078977317745dc4efb9e6e3cac1be8db29aab15e40258045066e414a024c57d0c3201221cbc31d064e0e5a6a6c2a708c640a25e5c4ed2521239614f88e4837f35346aa81bf03352efe16a8d5686670ccc2264ba1809647da5c5c295012242f47bd4a6194c21b743408b8a96af3bec6fb83eb1e012aa636a8bcb1f5a2d5c2318fe9232e40cc5d08bbf15520f7c0cc8d8d0d960bda7d6c6d517964bec5d0861b08c23eb49bd90b90abe07540508f5b177e414436d52fb86620f7c226872520ca298614581d314c11b463689022a5df15b40f952db8ae216ba7aac56903a615447aa52d987ba17bc96d52bf839208ca875c54f0542191a1c3c331209e3fec1c350c1a35a0a2285bc31b05fd427e30885ef25f5411608582669faf18342684f858c1e4bba741c295249936761ee90b69b330a441444b73892e4afa526c1d521ca1a2414346d58daa1a048928b7286af41943c1864a869f0d5c286834e93b3127424d85028b5f3e1433185af124d1b564ec8a4d052a1b7436a48e58a82191a36acf79149907ce61981990d1207ca351c1c7031913a671581591b3913462b58fd6899f17bc07b824a859713a426882cb099d0ffe17483fe8cef0cdc9a245f59b3238a40ac8e82835317d497581a88bf714fc86645f98aee41120d4d0eb03510ea614b86d4835317e49c88a990bea18140ea81a90cee17ec2ed85bd1faa2d3c2b980a125b22e1c85c846127062da20d4c5f90cee06a42de83a919ce2d3a1d4c1a90bf219dc2de83a921822a621d4cb751f52271a0d4c5f916ea238447286770bea17ec24b85db27222a640b28b4f08ca4e3c5b441658d46427c0b280a10ae60cc40ea84971f8a1bec9c08adb21ca07dc86b853f03520ea48aa5391a6fa19da9c7c3df084e3eca9c2cf6b1eb519de9c286770bf617e45ca85470bb6428c4e451218142448461b538d863e0bf256dc49715b54e2e763927f0e5d4e2629c836ea70f4bac5c75385a5d617d27efcfdf15fd4e0e1ef906aa1d717ec81ccff30eee40e47c890eaa27b15e41cb416783d202f40f1415382ce054a7b9c52b1d8d2b6e2a58ada8cef485c2fac5f50cee17ec7b98ff29db7108c89e4ed983ba3b62766c2970a11366e76d8d9b03e23b329c0c1d5251d4b068368c36a50b184496a512387ba0b541fa50f385aa4a1489150dd88462e9a859c7771e9610fa2fac6770bf217d45c885db2117182c8794b7f87ba158c305908a9543181c8594677a1ba2dfc33b85fb0bea4b045a6467796fe2a842fd85f527024e0c33b8b6707be3fcc3bb903908914e0e2fa85fb0a8e176c1538a9703aa249c14c89c4a7032dfc2fd92c1a5823fca86ec5fb16fe151c2ed901121b94dee76a8aa8a1bb437455085f526fa2a5a86ec5fb16fe151c24b90cd83aa4a3c84fc6db1eb52dfe5bf8aa09f67042c308909e970b042c7d94b7f8bf217d45c885bd07ba3b548668aaa96c32e148094aa18bea2e4c2fc8bcf13de4bd45324a9384660b122fdca930bf617d45b08aa10bb62df496a8a930bf617d42de860b1daa2eea5b0c5f50bf62a4c86e8b7c95274bac2fd937b15262dfc2ed8b61170240bc3c4867b21a228da5b0c5fb25d64dec54986050bb63d6c83586dd07be1a045b08fe921a62d1a9bfcf911eb54dee2fd92eb26f64df62de8ed4a6f7485c5c05379854e10ea8bac54122e94dde81c9124a2431c8437d9120977318042a084dd1c812e167fd90d696ff17ec2fa85f917724bac5bf4ae595ca2e129bac4dd09ae2ee29b9c07500e6140431d50678be6419a9b8c4f10b55419e2bb861320cd463e809918f22454dbe2c18396a6db0e5c8f2c31d05fd419e2a984f123ca344c25985a520ce18d271ac10b1c694dae0a18e70a6d317bc3b05367865242020fcc1bd02f207e40cd53658222) (q (ReplayFast.packedGroup 6 0x126c24e80fd042208ac07484fc804f037401382ad19c103a62e4849b093a17049a28634811b127425081bd033d021e1708c5c804f14cc29480e9010e03a407f85330a5203a46b9808d01ba04242eb85c1054a096c070802681ff03fc08485c90a52126c29084a10b821a8c31a85a7259d021e10980fd01fe3442013c027188608341c84027806a128424f808701c6009a07fc1090b9214842e084d5074218d464a40e983e60234557849b1546151c2f280dd051a338c502408d81ba0a8c04681091991023667080dd011a09bc15684a10936064408485c90a5214cc2e082a901d203f4109916d272e299431b9143272903f624e84a10382067a074c1090b92126c29085c10c6a0e845dd8a65192a4ed2046c0dd051a07cc2948533093a12842e08a1b14ea074c1568283132e1b7434f80e9011a45b40aa821302c6067c570806f10c503a650d84a1093606449cb40dd83e609742e38ccd04ee04242eb85c1023630ac06e80e104b1037607f811b185629d40c78ca301ba030462f812d01d2043206ec109197203fc53a811b1856063c65181b515fa126c57585470bca037435e8ce3044103760848cb914ea063c65181b501c2303c090886f10d6126c3698699025605f41398cd9060a187c97589d901fa01cc06e810c831f126c5758109056a08ac9bd8cd515ed04ae4358aeb09b605f208dc0ff021232e42eb849b093a12842e0803f04c2046c645819f034608343428773034a07045fb8ca304ae336405b886b15d64e6426d822281ff042424e84a1047204ac645819f0ee601cc8e280ff188104ae0848cb90472126c2508261185603a408680730256063c60340e981d23102405c291052627c23c1c86926862bf22e3c5c10a42171c14c82951ec6299a2e3c5c70b8214847b189f08b8f0a5c4b54391987630841308c3e85c3237c62c425d893a09dc5e481090bae17041708cb90b8e09641c880e104b9171e24e8a5f09362ed425081910b8e2bca170c49d05c109de29091bc84bb30ac1308c8a83e7097424e849b03e60a3461986db20ca41843c1874d176a09dc2909127101507ce08481eb03e60aa415f41f38b8214847b1810904ba075424e84a103d6068c2eb849b04364e3c12b880b0ada06640f9939b18e5202e24d849d176a297c9da8af285c30a644f4427799322f2212ec49d094207ac0d18c9d0b92170408484d50c6a07ac24e82e125d631c2122d2eb172904260848d1119520424294849b0a4212745e3824504ba169c64a8bc304f206644298c0918e509761228bc704d2127410d825d04ee2f0c307856d0d9d09de0e48277027a0a04556821b0b8214847b1810904d214a424d85a5046208b41938ac315be2544405829710e109760e48aad04ee04f408485290bae126c290849d0b8209e412e8c950b4a08c41938ac312962b7a122cbc7155a09dc09e81090a52175c29085c112120724122827904ba32542d283a104620c9c41d8078848b2ab40e4821b0b8214847b18277027a09a424d914912760a045e68bb715ee0a4c1228a62979b17042908aad1ec609dc08485290b4a0e84118822d064e20ec7d24909978e17042908aad1ec60424294849b0942169c64a890904fa09e40c78af70526302463b4bc7a4ae09e49cc85c10a422ab47b18bdd0526336c556c2ab19c124265ee8bcc84ef04242e485c10c6609dc67742e1978e066455642778942126c08485210a52169c117818d2752170432b85a50b9218cc6438d11273e31c466d81e117d631fc9cd827705c22422677cc951a21335626b8cd8897f12fc6744cd399a6319264ad25709361274530935917851c9e3938317062a33ca393c7271a0523ce24d849f11e512fe67c84bf1929334e62c84bf18d933462a385e523fe3fca654c49d094246aa63fd2eb177531c624d849d18c62e025eec49b093a4962127c24f119d24266888ce5094a321a431d05d01390c7e6548cb0821304245ee8279054a042413c849b093a2424840832910c64e440e684c9203a0c7c31885c120ba233c04e8d7497bb042413c8d790a4217047b18bdd19b530265db938315ed2f7624d8bdc9277126c9ce8afc9213042431885210b82302463f890904fe08c49d58c709213172429485310baa12740238045009624ec1cd841d118233bc4844c2783322e22604c10909f20c7c318849d094207340cf85290a4216a45d9938d19a2302424e8047127620ec6d781991212325c61383fb19213026084827919a213e418f85290a4216a41e5849d094207340cf8fbf1f4a24e441c88e903324a4c6044cd1863e14a429081090b520f2c24e84a1039a067c29985c11ae6084413f82ab18e10c7e24d831f175a042426a827915c2333e9da8a4e98ff126c24e8cce863f31fc18f4ccf865246d263fc1090c62127425081cd033e14a4299849b0a42170413f8c7f05620aac1598d7304263d8c49080cd065245cc8404c7f893a12840e6819f0a5214cc24d821118fe08ac9b34c719ec645ca18fc10904f235e4638810904f235e424e84a1039a067c24d8c9d190e066418f8aa298e3126c24e8bb515e631c452f4c7f821209e46bc8631093614842e0892105723d8c66d8bdda736321a18fca75030a2812084c49d093613f40e692910a0601d49d5828126be0cac18f83050b12333c250819f0a5214842d486a3057a248408441a79632) (ReplayFast.packedGroup 6 0x23e8e38bf5017232ba043c055016247ca02bc0330942127c106405597d602f402a80e300ae037c0e08087195630a405e8cb107f6016462d80b100fe02f40598bf501620004169831f1376023c61e82d706f64162043c05701c6037c0e08beb01660164058800105a6126c24e807b010e023415e8c2317e631a46368cd318ca0fec6308b970406315c842825118722732043c059011a021c0848c3504c2327207cc5c90b8218e407f80f882130ad465d40ff80020b4c24d82611922326c64783fb0c4a2e6a06fc5c90baa037c20e40f99982098464b405780ae2faa071c055016209dc03ec05918dd01565f5805900aa015c245848518d5015e05f8cfa80ab2fac05f85c90baa015420e841b08be01f467d405597d6016407180f900ae03fc02a8c23091230c207fcc69091233fa02bc00105a614c42908377091231ba02ac473017a02cc02c805500ae000424d849d01f62fcc62d8c6500f6063c16483fb19a60bbc58f8b970dd20b54389842a81f7122468440f997d602fc02c8c6719ea11f467b40e397d602cc05f849d093e07041818bfb072633da06fc31b1b5d01fe099816e80b302ec05a805923822f445eb920f17cd016605a8059180101f624e849f0a5d016607f805880f70ca42994059818232d2000cce5214a339424d849f23e20002002c5c90b820b82000c001034a037c24d84a1031a32a42df400181be000400281350b1d0016000886319d600141398ce51a1223cc67980c31a06126c24f91cb183200b48af86a905ca0da40b48be4800b339468488f304e60584490400199ca3424479827300fe09cc00080df19ca3424479872710c6038c093849b093e01ec016867900b21a4434b86ed05ca339468488f310c609cc23a8ce91a0211cc01c85c90baa0d0c1b48be30296214c049807d000a001c5fd80fb008a400c211841d021211a203dc273000211d406f8ce51a1223cc8db8135097d0006672849b093e1a646728d0911e609cc03f8d0919ca23cc39380df00f6218c00080e304e6049c134819f035603e402c86ff05da305481d8c4485db23cc176813522a63152176c37b182e30141da837d0b222fbc60580cb20b106ae1828ce4833f342467288f30e4e037c43180e304e6049c24d849f005a05f43548169237e2faa0b4c273029605a2000c0e304e6049c1348ce511e600e424d849f1a920b94031807506d2470407c867900b21a4437f83af19d22f8c25f8c470296024c03e800117f60fec8018c2e81f300b4017802b0ee62f4a071cca90da501fe0588685238201fc8f7407b99ca126c12a827319ca34244798cf9018646ec09387270936127c676804301f22fa401580e30cf2016434886ff1a920b940388343012601f41d7807b17fe0dec05440f999ca0c1468440df99ca342424d849f01f2037c0cf91bf17d1067e6728d0901f2037c2e485c10c7209cc35e88f30e4e126c24f82e504aa0d0c1b48be117ca2f8c5ed80430c4a11d406186d508a2067c0708bd3005a10b48dc840c833f2f840218be50b92175420e8bd507f623ec82540f9893612840d280f9037206cc0c68c7481f3069424e84a1198e06ac0cf8c9a81bf037c13986bd19ca3424479872701f2038c13980bb0056339424d825523ea33b2071c27319ca052c60d80e318a103e61398ce501f20bb40a58c0d01c630fa176cce51a1223cc07c80df04e602ec01586bd0e4e0bb48fa8cbc81f3037c13985c90b8218e435e8ce51a1223cc39380f909ca30646a480750b1f454c62444e584e602ec0158ce509361894216814f04aa1b54479849b093e352417280750686114425f840d008630b40708c14881b126c24e8059081a1bfc3a383b5075e163c38c84e5178a490c8084719a6ea171e2f392c0897f305c8a98c46885b1894216827281f3037c13980bb005617242e086390d7a339468488f30e4e052c17680f90c4a10b63e5878481f303e467540df84e61af46728d0911e61c9c24d91bb107646dc06f8cc101f2095467540f9837209cc0a580bb00563394021915f0d2600ac33c86970936128424f8d4905ca01dc1a18093000a03e40c68c8281bf09cc6728d0911e646ec41d91b70296340423980bb005617242e086390d7a1c9c01c85d5093a11d465f86250372214c4318ce90086457c33c80590d261a5c38c80df0846171c6a48bfb00c601dc8018da9083a12fc5cf40df8a5214c406f842d185e0fe40239003073611a2431c2ed19c9214e1398ce51a1223cc8e6483b84e6339468488f31a9201d48a991cc8ee72f641288bda8edb26ec4e082eb13551cd62f687348da7010c0208c908d7b049c0928cc08d0b030c64240fd893a2b8c34280fd09c22bb234cc34305c91a1624e8aef15c5189e68286d48b8f126c24f82e519ea0d0c1b4807d17c514ce24d849d0b463f1a1c8c3db07e90c1624d849f237d0bb624d825485c318dc294849b0a42127427e93ad0b5109ce1398d0c84ef04ec0b7427399ca31bc6a4807100ea474468440e381c6352412ec07502010886023804b083908360229108840314842e0865483e7034c1b2809c8383127424f90b6831f06f41008eac825707744aa411b8eda189a084c37b05d903fe03f8faa81d314a429093a101d24e4c2d340e981d214841d0904303824a42074c5c90b8232a407440fd89b2135c53040e981fa18d206ec5290a66))) (q (q (ReplayFast.packedGroup 6 0x7842df85328bb701942d7808f00d208ca2d7c6250b5e1a142ed85328d0b00cc01b81da8c4b1894348828d0d0a42849af86ab80ce01a4354c23d05021a5a34cc035006600dc6f181e11a5108f601a8037047708ec11e8de28d2f00d401b8eaf048237d2348c625051a1a14850935f010e14cc2d781d10ae2023c007885110c22114817878d1f8a41840fa923d0142215c95e883f0aea4ad442446858c4a0a3414f8035006e1a1443381ff04f2485c4a34685853e18942d7867984723eb231ccd0f06fe1aba312c5330b5e176e0e885bf8ae23e1a2d7c5af0ffa17fc14f84e5092e20049af87df08361e243f583dd26d116be2d7829f214220022d7c28d0b1f3e2c299c533053e023c4199217041a20b2299c08f1032023c406808f0fba023c14f8833010e209401a80371d861e8a1c9c03700724a2214fc3930a66389414f45338bb6179c2f284891199106e047902f0fb90e4e14f808f07260a7c2a0858f05321edc20d829e87272044305900c853f0a7c87888d8853f14cc2a690f1011e00e41c98625053e086442288dd10321fac14e85ff0ae242ba14fd0f1011e20641c985af0fe21f7c14f81888b5f0e4c878923b10890e4e2998343011e016c1c985bf0fb90e4e299834300b615342b883930fe207442d743938a660d0c02d83a9072506266528c9880b7016c006800b00220622312c5e9108914ce87885330fd5175e2ba8bca8727023c1c9828d017a1f742c7c1d525b50e4e01a803703fe09e41c94533a1e2163c29945bf904a127e2f2849e8b5f0a5c2d7458f835221ec24483a9119914ce2a790f1011e182c299882b10ba15c42f492e08a67190c299822d0aae21ea299c08f0a663dc43bb8f4b205e2062299c54f011e019c032806900d6203443085711e563ca2297c5dd0bd2218225fc553097d132e01a803710b112fe01b8039267112d601c8219182624521c9d2170ff90b967f09178811f023c17290f10725106e8599174876b17cc24442ef8bd60bba172c2e509960ed420d880121421fe220dc393083617ac24b852f011e182c01a803703a612fc433828f030a3e7c25a83e91bb512fe297839305ca00dc01c85f11ec6195c2ae885d111a0a3c0c282d51d65106e172841b010e17c432b891a876b132c04782e5051a12fc7bc90650f2214cc20d808712360ed481389148a670a340478f790db2182c1c984970bd64c5a25fc4cb011e182c1c980330072200427287f92632135425f872f1d8e1f8c95392b10fcd132e2658393006a0034005852f0a661f7c3cf814701ee0a446e245338a5e023c21f806700ca01a403587891ed63dec41087aa8a5f0b9401a80370cfd132e146808f0ac6132c97884e59002021c3f844cb8726023c2f5908a897f0e4c2f58497011e182c36244b59002219c7bc92771ec1127e3058ecc891300dc01c855b097510b62aa8e928857154482a420d806a00dc106441b8072249410c893e881b1854276863287f7058c66243b589da4c621c9c08f1ede1e247b587eb1ef61eda1bec7f918261fd2172c08f242e0b9214fc29f0f3d0b9617288dd21e2023a172c2e50ffa0b9497587ea85cb0b9417042ed8c163e7a172c2ed05ca021c18fc91f010e4bac4664303a5d62112172c2e506050c16006800b006e051c728430391ba22442f5917f10c21f24177c0f702c10bb601a803705c20bb417782d506061ff418282a303fe0c7c1bbc2950f910c7e019803700723acc77c8d5705623b62182c8610cfa1f22181d2eb05d90bbe17082ed010e4bac48f42ed811e485c46e42e5a42e023a170c8e325d6251a16cc033007235bc79183491e710b5e2658f6085930be4281427384de1982128c5530975038e0718376841b0a8c33f41c1892e2ba20d5c035006632020cfd27d0895042623c866e811f023c7da8108831f131c2244171a30a1c7a0b4c8e925261f54043892b10da17bc0b0c29b2595042608487d4826700d401980371a4e07746f04109900e0424474808f10da03dc0338065006a00cc0078037007201a40358ec31a522b7c048913f0ab62262084c8e9011e00d401b827903fe0a3415187d5129e201c89880ff83a6297207dc2d50122353a071c33707a9023e071808e81f304946f940e381c60034005813e81c7038c07c88c700ce01ac22280fb202a231207dc067001a043446e842702160a9c71640f980ce003481e810f23122312077c5e725a9038e9758ed50c3623f41ed91870ff902f62a3854f0fe10256433826f128d023e47492eb1291023688f828f0d61021e2fb84b4800f02f40ee81710d5a1aac370869305b2001c04a407da28606a48ea407ba0a226f202bcf1706fa3c4a02acc3500fa015c07d805700aa45b49098365010e015402b921306ca02c4047807d09361284914807b011a09dc06f81c101f2330a047c05500ae484c1b2916d00fa0af4043ccb3016e2ff202bc07d00aa021c07f808f01c617542eb8057028603ba07fc00105a614c4290836f226e33d405c8bfc811f01f402a913b010e01f400082d30b9214a42ea85d7093612842e0808f2452096c07f8451090e11f431b841b0cde009c15d91c5183a2b245698fe715a903fe047807d08ae14842e082bb1ec5023e02a916d011d021e03e80550162021c8f981330bae126c25085c100ae040c04792290576095a043c07d00aa021c02b80e3857a) (ReplayFast.packedGroup 6 0x20940cc8d4b1d3a077418240fb806e2f7a043c037000e023c033800d001e01a404388610ffa251c14e852f03360a0407d891f030a043463c40fb811e20b401a80370072154c25f84b711ba24c426a860f03324c1476583e91bc9021e0338069010e0a043ef800710ce019c032806900d63cac034808f001e066c033800d1de63b3c130810d1c55021e0348067050208f40348067050209bc7794007839e00d401b80070cfe01940e780072142023c0348233083620343ef8625080d001e20d80fb00ce00d40358303000e212c4308445041a2112003c303000e1a6409980870c8600d4034806b26be141c3fe84e5063e1a447094303860603ec7c14303800e106c07d806700ca00cc034806b109621842228845085235a40a887aa800f106c0e78035006e001c0ff830310c1001e0e780391dfa00cc6ad80371d6e03ec043808f00ca003c034806b093a4d7c8bf8507033608cc1eb8f051d9e3b7477f8349000d127603380690501106e0e78067006e01a411c841b093a163c75b823f05023bca2c7c41b04721aaa24ec41b0472073c033803500d21aa46fd441b839e17c47b186590aba03ec22a423d847a1a5a203c1cf006600dc0f0cedd1aa6078475541cf8546073a1a0c14b1a5d0c7e047800f00d2066c939430583aa4bba17dc56721d9073e146813301f6023c032800d0016003c03481cf0be2184c17d830505560ab415780a7027e18dc31a819b046e135418f880d0682212a18fc069011e003c0cd800b00ca029c07d808700ce01ac18f882512160d060b18d7b1c7e07c471e431f884204cc31f808f092e17b49da86bb093a42e47db840707b23ecc3f643058266184c2f880fb010e18fc033800d001e01a40358c8922221c3433885010a5218cc11b840708790bee09986130be2021c04787a30f7e1ea43cf854b030a4be43c341cf81f6021c033803700d611140e787bf0f921ef43db87a90f3e10a40c28ec4841b10a470641cf806a00cc006800b006e051c0e78e511ba234fc11f814b1cb60ae472641cf81f6019c035844510c2212c42284291cd905a604781d503a61f72099c169053e04ca0b4c29f02d2252407d808712560194034806b26be45fc28383d71286226427082d882d30a7c106813382d2201a07dc63f053e023c0058011026617c42c28305092e03ec2aa8e9305f60c7c01388391132163c2a486ad098a22fc1a0857308360e8c3a881cf03a21674342441ba29a106a356c3050266161414f831f1132152407d87d505f6019c03284d526c602449d7441b853e24e4047883900ca002c008803900d602ac45f82fd00ae106c80986170e42241c83081991fad015e02b8da4883711e480986330e4213547b9431f826603ec2aa8e930be2184c64492230aee11ec23c85a9056218da17dc13301f61554749829f11d2184c9118577233a3f5417d847b0b4a231445088d309aa49b207dc30502661614043829f00ca0044034806b01f623a443d88d90c263f5417d88a107a2234c17e8501074e135c8548f2505d6231207dc3050266161414f808f00ca01a418f88391132250c3ea88070466087c07d431f860a04cc2c285f1010e023c034806b0c263f5417d85010c66108420d831f210e204220dd08710e90c7e099861305f615cc18f42fb9faa023c007801100d615f417d431f87ba04cc30983050b0a17c4043806900d6140431990a90842421c446887f23f6221a182c1330b0a021c14f808f00ce0194034806b15be209446688850c263f54456830512360e9c5b04305810e0a7c034806700ca01ac56f81330c263f5445688cd011e20942f892230aaa467495b847b11e2453489082eb122904ce043831f011e019c032803500d201ac20d882d0f4a0c14356881108a24cec40c880d04661f7407b81331bdd1ab604783051056466c40c4305811e0a7c41c85df060a20448cf881888370a7c20d89490d5a0c1444888dd0bd6467a356c41b0f920a7c2398aa911ba01a403580870a0e023c0328037007208cc3fe821f01f622442288eed1dce129475440fb806600e407d441ba5d6106c35886ad1eae4cec46c828d108a138496687ea8d634bac3db46ada5d621ec97587eb0a92106c975849703a223642b38e8288374bac2c483050f6e21ec3f581d508351a4627084d9125d1a1614f85a70aee201a2dfc5550aee169a2d7c57d0c320bee85c846105f642522c7c29f11320b54474441b852a024401980390a66106c9af82a3177e2362299c295030a3d9c410441b852a211442e83778bd64b2436d8f7a860b1144627429f8a6615c47c48305053e485c34287fd0be214cc2d783770b7e1fe429f858f0c4a15c401a803300720a341208f631a52380c2ae84a50fc6106c1a48ff68d0b14cc2d783770b1e189414f85bf030a0c12312c85d043e1f7a2c7c5af06ee01940478069046600cc01b86250fbe3aac6a981e10b1d189603285af011e01a41198035006e3aac6f8823f04823b5c76e82ab1dc516fe032808f00d208cc0438035006600dc48d87f110a2087c7558df11aa616fc11f8edd1dae0ae43df814b1cfd16fe01a803303c209046914377a42e0a7c10685330ae21ff41bb92f0853f0a7c2df85af011e019401b806904663aaa14fc29f0b5e24fc2ed85328b7f0a7c2d7893f0a6616fc2edc21f100116fe14f85330066176c6a9880103a2)) (q (ReplayFast.packedGroup 6 0x9a433040379bf6052c6ad403587ee16cc1f74033800e01e439181cb0c6900a62c0926103760c62008c55309e24842007c5e720da3d3a006d13b24ca0b0a003c007001e0a5c006400f801a00d4003400d800e00340b485e50a8e249a006c00f000e00440d4800d0fe212243f180290ffa00cc01ac2990f3d00ce619905b1ea100a60088037007206a425c84d5000e023c26584eb0d7500360068007052e003c1ab8c32801f00440478037007220941cf853d0fba05a4003829714ba001c14b864a801b001c0088037007214f41cf80bc80171acc3bf864a800f001c0078895011e20cc0ea802918661b6c35988010016079c3e7400b800e20040478833005230cc36d9061001e0a7c4a78011043e24fc02d8925001618643098935247a251a005c0071002001c033800d021a002c0478065014e003c44a8833053e253c019821f127e10ec01a82af0f9e04fc0488d2d1a56056468b40358052001c0088035001a002c01b81ff05661f3c09f81aa8053001c40082950f9d003e003801103521224007893f0aae08b4170400f800e023c41985db000e24942c4806900d600a42838007011e20cc2b3829f129e003c034819b03aa49cc65b893480531624047806500d208cc0038011053e253c30989250b12023c006800b001e01a403580290a0215f484a90e3082219bc205813f1202042c70a4029800e01a4047800f033620cc14f894f24e624d426b81991d910046003801106920b82008c20d06fa023c0038011106617a42a090a680230df40ce820d000e004418f889480230254008837d000e00a41da81bf0f3222e448881651249004611e8067001a04341be80950266073c055809500d6004417e819d010e023c03488151022209c40f83b505d6042c41285011c6102ae04a806b00220bf4106819d000e02ac4698887126a23d486d83db076a184436c81c1122902ae0058065011e02540558007037e22e448080a105d6042c6bb41bf863e08320cec095033a021c45981bf075a22a4032806b06860f4411e8069026622bc0f688b50a0a137416c41ed841a001c04a88b9047a04cc3f3829d115e12642f481cf114a183492541bf812a06743f38095011e067440a80871166159c00388b90a9a08342f4806500d60d0c1e88033007201a40e8829d043e08cc6a88ee5195a0d1c80b419d80ca01ac043809506860f440478033006e01a40ce882b074e08cc6b387dc833b06742a881d103de0cb411e820d010e001c0df83a7127e3dc43bf9281217224ba0dfc065010e023c034823300d602541a183d1001602ac1068033048207b40ee81bf1a3509062a881d100ca021c0478069046615cc196806b012a0d0c1e8820d000e00d401b8ded1d4e32b412182411ea6375c3ac877f0b32191c49f41ef869602840f7419d810e001c3fc819d10010d2e11e820d010e001c1d383a5127e1fe448785e9053a118487e88f8837f023c01a8033001e00dc6928d471aa208fc0f881be83df0194043808f00d208cc2b9832d00d602541a183d1001602ac1068007006a00cc01b80391b46346c6c58d711b2a0e141a581dd0482090c37b8779100107b6043806500d602541a183d10016023c05580370142362a0cec543041a17a432283a70a8615cc196806500d6021c04a834307a208f4005808f0156003c034877f0eee1bec3a485990b2613540f7838317f20ba480c92a103da06746c841ef874e150c047800f00d207bc0f890190336324a1b5c53906e508f614f820d010e250c04a88bf047a1dfc4748749000e253c2a0806700ca00d401b806900d60fa41c9894906d622641da8adf0faa4a4c1ee90ab094a378a1b5c29f011e0dac41c4393853e023c41c84d509c224ac1c9889906d70ea41b543e9800e0a7c4a785e9011e20e42b383e91ff108f614f80871286001c4a7820d0bd223943ea4095853e021c04a8943041a0fa411e8913100e001c14f894f0a82023c41c85671ee248d43bf892b0e9216642ca83ad09aa0e4c44c43e9853e023c41c83a9843e201a11ec007053e02544a7808f107208340338065006600e4034806b047a22641db833706e6201c2ad829d03a23dc49198ade847b021c04a829f011e019401980690466201c95d87d4812b023c04a820d000e20cc2f4823c812b0df404a820d000e087c18f880086fb021c003893f0693446c1064095841a446c04a431f8a8248c211ec08f1fd2207c30883df21bd025611e8007011e20cc04a861303aa3fa448083df05160c0e308810b20d6461436c423d800e021c49f800700ce003411e84651202043c006800b0292462211ec007011e20cc2b3823d217224d211ec60f0d9d08361068849011e433c406420d841a212c043885d011e203414f886d00ca002c0358fe9014e0f54797883e841b0834047880d053e21b4032800b001e01a47ea80ab107e04cc0ce8857014206646c9420d810e2174047880d053e21b4007806900d61864309819d10ae21842828e20839f184c7ea806b002204cc17e8067001a1184219918a8267023c007801100d616ba07dc821030a3e443c34087810e001c1524087800e00e4043821901f6219c3ef83a910a103ee00380fb099619e440040fb80d2023c007819b182600e410c80370b1203ec3ee837d0fe2066435d8e9d094a3b2a07dc069011e003c0cd8039043200cc01b80fb096a) (ReplayFast.packedGroup 6 0x435413e90c90602014c10c85530aee06fc2d24053916220a460f88f680a300ac017803112521e6c4a084f10aa60b741d082a1100a22f441b88970a9e074419690190d5e1bbc0f2924706a1013620882730666014409a804d0c0e1e4c2b4805310e60a844588fed0f1219ec8ba889e854317cc278930709e60df421c83f680a700ac017854d201a22c4278855307421f9440981d10cc61e3435981e905421ec2026c04d0bce1044303849907ba4a0c203404f8bce101a026c333082209cc028813505ba181c02684210866235c7f6878b05ea4364461404d85ba181c46b8fed0f1a1e243a4867b0ed21504239804d009e014c017803105ca135499483af0dfa28442188f1f095e3b12172c63b04f2210c2f484b485bb13c41034135919615a42f38fa308ca1e2a028c27300a20d9c4654069806200b4210843311de0f6c7e7870307e50146208833307de0bac2b486071e9a1e3483084c109aa1e2c17a86fb05ca17cc139802b005a0d240288069253221e43ca855b05ba451c7c08d651c0e0d8c09a8f270b223ba4113881680a311cc029805109ce1b8c38b810b009e014c202840307b610c21f7c2e51542230a172c4330c2e446468985f30c6e09a41f7902705ca179c2f4884287df00bc016885b0bd209247be86c086cf179c2038f69186d0cce20888db010e25142f384070e0a1df486887fa84e7104404382730a920ccc4a283ef0e6e1bd4255433384e610441b38332895700ac01883548667183c04383330bd62382199c549005e00c425687370e1212ac19988e089571524018802f095a1ce436484ab0e5e1cb47a5863b09aa1d344188fb5204a2532255c02f005a09a413c824910c90cce018802d084210cc1f983db11fd09ce208808704e60d9c44983331f6a2534985893d0a7e12ac39786071e964092199c831066624f429f84ab0e5e1cb491744b783321342199c0030aae0f0c4188333096e25343038031000219943c684b9116e0cdc29a92e70af2481426a88ba89730cc456d87fe896f465423088b711fe0e4e306819924a10cce4188499066625348ca9223116e17ec49e433390621e5c017833311fe10cc88c88650bda1cc449e83c307250cce41886690f1a41840cc874d245e0ccc26a893d25ce22da25ac7b521d61fa224ec29918650d9e017803119a109ce2088087128a151c1f787390d6a1fec0438945005600bc0e981e905421f1a043c02b005e00c4043849d123a09cc447845106ce3d5c42f828d0ff63d842a5873903a64eda139c087093a2474015802f04e6236a24ec5f72666417442f888f096e236a043c4b5093a126425c84bf26be4ccc3f789191196158404344bf805600b442787a710863e9c1469114897312dc01580310fd21ed42a8829b06aa1bbc7c88f78896f17bc203927f0e0112762c2802f005a220c7d39333051a20f424e8878896b161425a85490a961f8225ac02b005e12d425b82730fd112de25a84b7051a12e401780311f2e1b9c20d84ac897300ac01782730f6912de25a90a1005600bc018835504e61bc446b86e7095512d62c287ad0fc212d4850888b10f212ac2f5901f080d12d601682a302c220f2255c02f0062135c255441188221f0a24ec3dd0bde4a2c125c6c70495104620882950fe5122634e846587ba1c1494544118822106e2d9802b005a055c93d869a882300ac01681570d3a1c14468840787ba4a2a1fec02b005a46b461943f784fe18ea1f7c02f00621794256400b801607a21c0c60d05d615ac19883df0df20e02003c0071e010fa60038ba087ab001c83343b5800e16b21d4c00720550e7e00386d6872b001c7fa4393800e46921c5c0072341089e0038226870b001c38e4383800e1dba1bec007158501e6003807886af15c4800434b92b249b44b1434983320cca1a3cd5b03ba3ada199cfd70e7e3d3218cc43309190b2e2ba82ca811f04ec04741618bda058217ec1d30a650b862f39010845b184411642d98a961cd2106c579041901a61d38068811b074c046429f825a05ba14ec5eb224509ce2a490f2848f17bc12341e7851e079a133c61b2179096e1f0833284af06a412b42598352096209ac135026e18ea121c5eb240509062f592c8847b155c858422d87be41da106c337253907be0d4896e83db17b43a741e78bda4b2a0e7c553244106fe1e4915c8377146c28c83dd1b3a426a0d5d0f70895067602e8013012d05a66d98e051c7104fe7ee8ffb0ec904ce0d4825a825f103c86a40ff825e0434088841722dd02f664f8395240902ae2778aa6812b001c7d24089871602b405483d5079e02242bd906e811f40dc22140878aa2074c7e9407d8aba17c431d82b71ec501ae09b807c80d30cb42b2838080cf15140e8821f03c500e65c081d3051e00e48c9911e807300e45c0854b172a45dc032c28f01fd00e626a828f03a62e0401c91f718c615542ba85a7043618e201cc63f09aa0a3c0e98b81030a152c2f8803900ca17f430b861516d62e2426b8b8f26322a6c6198c270ada1b6c36c826720c207041fe902280cb17b424b80270f0e18cc2ec8f9107b230cc3468a9b0c1e18445c48b6b0b0210242664039851e2e040c2854b0b9a00e43c392f9153500e626a828f170206142a585cd0b8a00e498c91f70f0e016e7c8882080732e042f68b95007209cc5c9403989aa17b42e685c50c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x9ae21884f1041e15541d090650f2209ac28a81d51f462812135c6db20c23f1421884f1041e15541d090a1044e002c146935f0b12119450d8a5f10122814307856d03323e14182874d03ee408c135826d08ed119683287910aaa10c427883a1044e119481389fc88ef02dc1858224843b10c4278820f0aaa0e84850828d044e08744a9896b12c61b7c619421d8aaa10c427883a1214245f414682870c3e1624113935f21420a3400584310aaa13c41d0820f0db6418410e90650f2211dc813897a88ef187c2c4822726be4284146800b0862155427883a1041e1b6c830821d08cb182c8328791226908764f487d71306265c307856d03323e14182821d0e9a408c135826d06161a1a218d35f044e04fc218847713c2276c4c68fb5041e2084232897888ef04fc8508f7b0dba1a0423b8c89055a4494225832f06622c3c29a8b4688ef04fc7bd86dd0d0210c48928b8088cb13549724431844e04fc96289bf16f21b7c7bd441b83a6154492644118b56169c2bc934c83673a7c73d8ed31da2379c6c781b3094a0c4408f803d0d0d0c8619082b71d4218ec012926e864316ac2d383210af20b7c1e7802500de062a107d0a10b7e03761568c88811313e42bd822b2086083c96883c7008a025406e8088880f135416c43fd86fe1b021c5cd9d265d067e8bf8a0a82e33dac807819e827f28dc09f92c514b105b611a818c82bf05b40b5815f000e10dc24583b482bf05b40b5838b000e0f248d1414987960f2404a863b0b460b1209fc13f0c36052476a89fa827f29040b8813f1496118c0af413f829227ec76a82a71f6a186452a8a51084e04fc51890d90e16403c7ee8a2307fa4b4427e8f1087fb135426e92e714a504fe0a489fb1f6a29542138ed50c3229441ef856b027e0bac51183810ee20e8c1d584d50bf2294a0a4c14907fa29420f5c0a1080505260a482e903aa0a2c36d86d90df60bd49808a311fd229043088ff0829307542be861903d6489c269801d004206540a4828b0db21b3417b8a411fd228c420380a11b01100e0cc856d0805101e05780ad003a01bc0cd440383aa07dc89586b682e342e42018a5082bf28c40b889fb07be101c390871f0e4a1bec17a86a702be435a203d04f146105c6518904f0e3e0bd40b88a550c060f7c085840505d6425c528417187be0cc4309810b0c2211340b89270880740cc4fd83fd83aa15b40cc8f5b0db61b647e286cd03ee0bdc0508a411fd228c21fbc02500420f921f9cbad09aa333a1f7c4d7223d09d60c68275267d0f8e56b832f1436265c215927f0ddd0ebe22a92c686cf01d48614325864a0b3417143638aaa15dc2d2425784ae08d40cd43518522112c7c6927c869f1264175877a8667074c3ad91b2863f126c2f985d885cb4e2c5d8908685bb185427582738be618d2113d0a10aaa089a125c2a3132109264b388211325089e30a84ed15e20adc7e542138e021b042f780f7048e460c1f841e5a43230da0dfc51f0cdd055e2aa85a8826b024437986b3264a0d3a072c4770e56164a052d2191fb9021e56e8a4903a60a3c5b58069a5560a22027c5510d661bcc0488f94805f00ac0178031005a378469083691bbd002e208804f051a002c3e687ff00d224344a640699f6a0ff4418400b80161e7403488051f6a0ff43ed40698e2a143c0ea864b0fb61ddc7da8f4b204e2012005c1d30a9e00ac017800a809f0a3415180691086013c3d34069805600b403487b50fd2074c8604069806200bc01683dd0bde092c1fa40518c2e10cc689404f805600b420d848902ad0136208808704e60ccc02689230be6013c4a691951f6a184c45b883100a218cc31b84d504d2418a028c4210866238447f860d05d63f3c3879061096d013e1998411010e09cc02689230c0e15a402788ff00a223841ed842100a7042c8168fa280a31044043804d066609cc491804f11fe15a4303805300a218ea029c04f11fe135427a84f709e224f402985690f2e00ac0178fa30f1a1e2435990611ed61d743b5874d032a22dc418806902d6029410d87ff0a8a074c0f240a59ebe0b1a034c58700f2089c1df80a5042614e445d40538ad2181c028c26902162d52027c5690be610cc30b91190c6e2194134910d005e00b436182490bde2382026c33304e601340288411009e014c49485f300d20ecc48240698c1e126447383db0bce00c4016868d0d821c04172903f07e5014e2088031000219048ca8fb50c26014c2f986330c6a108421b843304f2432418080e500d206fc40e4069805a01a444f881705d606646f440698c1a1264018802d0bce0f6c94183f280a73ed48ca80531156208c46588ef0bce0f6c30682eb00d218ec1349214809f014420884d5009e24a48ca88ab026a014e7da882322320c7c427404f80a60b74380804f11cd0b96017802d04d209e443585e904910b767c890e90fa5014e27a85f309aa15042088031000246547da805305ba204c44f85e7080e1c1c830874c85bb3ed426a8499219a49b440e41bf863e211a072c0e524b5014e30991950c820b92028c411093200c400080510c824654309805309aa06fc2f984f509e20b74172c43308c20f8c678936485bb4654458841124da23da0dfc8ab1232467409ad26d11dd014e20880531232232c8ce88ef0c1a03ba029c6131f6a465420885f30c6618d421c84370866) (q (ReplayFast.packedGroup 6 0x2547c28263150a065495941af8be23ed43098fe920ea060c58e911d14f9060e22a908c825f05dc25d40b180ce013c0058005165a2cbc2a2828f10423ed47c88a7b0162087c1828b2a816308e42f886150afe41d403e8b288113152c83a407d8c2a01f2033c60b000a3fb487a8b12809f001400585f1051e074c41086db1f221acc0278b070a8a02245858fb50c2629dc83a821f00ce2c0c0bf8feb09d64bbc5824089800a4c4c583404f8016013c410407d89d64d8202cc54510421b6c3a48fe28017002c148895680170014513800b143a016421f8a2c80b33ed44fa8c33009f1b7434090d2801710fc5168fb50c263fa44fa8a2118660f7c1814005885a01f4005804f21420a349af8555044e001402c80890162256c095c32f01bb438489940b1892e02c44b1860f1b3a033638f9012816303dc6d38701053902265058a130bd60f74809860f24e101660e9804123661acc06e80591582262499e8bb280b314ac763824109aa13144c3400580160014027849721420a349af82270076074c0208ab9156602c42f5860f264101069da882109aa1b6c36c863b0a561b0c13482d68077125c5038957144a287c2f6860f07ba1934899400b8016013c9af84d5044e016401d80410112033206ec54b092e0cb498e928115b62bcc7da8a6e819b013c020854b03a60164002935f044e2ac455c80b1253e1b6a058d0a1051a0a1a044c1d321420a34044898706ee2b02044c32d01122b3c4c78ec7232210aa044c32d0a96074c94091b28083002c26a855526be013c0028059092e281c504854914163b1c121872f25ba27ca01dc08900821b6c295803b0f12002c26a804f276a01640028fb501623b1c5179035147d02c650e90351459022602086db00761cf4113804f000a016400584d5276a0224512874d13e9022629585491d8e28bc4fb8a39065a07549404041800a10b4850828d0aaa0104141403b8016135402793b500b20014850828d26be15547b582832266143c8be803b12b6090c4ac404188aa44cc242904322f9002e850935f085a013c00284a305ce010411782ad0326002c23c81e280171554216800500b2010402784a326be08bc0c9822721420ab40058fcb0c2e083c173846f03c5010611390a10aaa4d7c216804f000a002c10783a100b216ac8d482a90589002e25182e72286187c005858904fa454415c82ab056e064c1d085ab2192484c2428411016203340d98089025e060c02080dd094a3b7c6ae814b025503766b08ee103ba03720c1ce8b094a3a22097cdff094a37f2020c1850306010408f80dd094a3b7c6ae91550296136c4b140dd9ac23b846cf814b22ad02260208ebf1cf237747528eb91b120c440db811f03e2088a02cd35f0aaa42842bc805922a23c6a02cc55500b213140028455085901662168059090a01f6002845480b3013c9af8555214200142bc92b92286089c82185a904360aec1568c891d1a128c8c684d5051a0164700807d1d763bd46af823f029625b4182898e80fb128c8c68ec11dee358c11f814b068a25544cb8f55131d01667f2803b930a4ed44ab4005809e128c850822700164d7c2aa85890c7e0d0c01d837b0776355429a83b925ce332c96882b705760ab41be918d022a01f40008cbb18f631849d2800519be016460186d303620c3406a407d8af2482492f92a723e2007c01281d880771614850803b055632242368f0e80ab008c01282368077013c251935f00fa463427c84fb085a16148508227001615542c485f10c7e444c104821d020e03741308089055a04bc23684690c2615dc31b815708160d641b283c700f2475c00b803b03b214ec0008c5d181a328465e805518ea4e8c08f81af060e089206ec2af04c1022688980dd0be2161410e820900fa13e427d90a126be09841568089047e11b42bb8157078e01e43d5880f10823ea44264261991211b20a3d1d723b6051a044c63f21421614216807d26be17c410e8107044e1554156812f011206866f582611b7904be023800708da0f1c2bb85a881bb4d7c21685f10b0a087402784a300fa463427c84fb044e155431f80dd06ca4ecc2d4857708ce185c31b840f01123a8c1308e2281bb082402784a326be01f48c6842d0b0a42842aa82270be218fc135812f03420374236426b84620f1c0d0412f843a13e427d8079002e166c1ac812e843b11b42348613086a18da097c4f909f64e9c23684690c2618dc21a812f23ae076429d8c2504c231ca104c5851f6a11b20d0c07d0b0a013c251935f0aaa17c431f85a90a5215dc8b5846723e20c9430b87f681d3256c4b590f512a9022627d81a1208602241ac857b01d2082203ec585009e42849af85550742083c03e821d1f9618ec30b846704d609b603b8073087909ae25181930552078a10ec4a304fa0aac0c9846d03c73c2478684a51d7901f6107842d0b0a013c25190a106c216ac15b82ad00fa3f2c57a8617200e119c732404fa14210b41468431002213c4834817f043a09ac0e98f7b0db61b743598681009e0d849b8821b03c6081e286844a809f09ac10e935f214210b4218855509e23dec36e86810db21b0c146906905a600440bf86db009e09b41038321a1a62bfa103c4f10022081c190426d986e133c22a8207156109ae13681d521420a34135828684db10c410e855509e20e849af89f32266) (ReplayFast.packedGroup 6 0x37601a803b00120bf430b85f1055618dc21983430052060c5b6403580120d0c014861700760a8c14680050be226244ad89c30aa2074c06e89c90ac6208407d86db137e00d44e08499100503767da8fe912e609844d5400b8d124272004c02900760a34004895b03a60a0c36e86810896112428983310b6e26ac7c78fe9139100260cf80090052185c01d828d0be2002c1d9843309aa18dc50f82690556074c14481ed04ce41945878b190f2200d48138b108017067c005800980760a3400481710f123e8c28980dc81470cdc2bf839a804f05ec0ec801b046d0026014818f1fd200ec1468a3f03a60a2436e86a50d3e1a0436d9061054600e40028b8f11ce009c2c28b7711d60cdc1bd855d1d26185c31f8163043a112c0aa825b089203cc289833507b216dc18f90ad17120b9454d85870a76075c89f815d06c2027c051839b0d2a0ba4004819720450b960e9821f25dd063e2c2802900760a34002818f146a2d145b88b771f6a0984548418f805200ec146800505ca3ed40c78a951f522d2a172ca3f16a2074c90c90d2831f050c2c28029031e3ed451f8b5108da15948698331189a1d6c390418f80760a340b886b70be200a430b863f03c628bc54385450ace1cec07d818f168e0f642dc831f066642b40cc922c83c7434c39290651ef60a240ea89f6833f00ec151828d000a0b940cf8a0703c62aea0cfc02900760a8c1468005033e2b449898ad685cb00a401d82a31f6a3fa4559803b05460a34002819f15a229ac1308ac085bf0a3498942d7830a463a143d01304eb1c948328f7a84d717c4120426387ba063a014c02903a600ec146806884c3087c526425d83a601a2121c163224a1a84392421d82c646bc14440298c2e00ec14685f1005209041218617007617c412e905d076610cc4ab84d50c6e0aac127826712d6182c10e425d848604fc01485ef12be0974845896a84bb1e743d08fb51fd2254c0b28958848717c430b803b0c7e00a412184eb215a3e743198409063d090e2f7824312c60f7430790de8487185c146824187ba0972097c05524aa0b7c097402980760a8c14685f10052283c82e8a07047f131c809421d827e3dd424b85eb05aa3b1c6fe8f0707ce1cba014c03b05462554146821d027e00a450d8fb51fd227cc5048163228900a601d82a3000a2854146856300523e244f9402980760a8c14680291426088e0b88789204d087601d82a3000a285424b853f0bd608748458a1a843b3ed47f489f3219a28220f1d313157d04ae30a8fca80830f6c9418390807704ac01d832f0082063687088208257010401d832f02560374002865f0be23fbc0f1412b80760cbc002812b14c63ed44ff90e11eb504ae020803b065e04ac06e896a825700ec19780411f6a06342b3812b12a506367d3813f08961c843928b7320ca44cc8be4041807606342f88f630a7a3e9c0028041027e285424b832f043a088c50d421d800a063450a8563043a282c2fe900a84473ed44f981d50ace3f447ad421d831a3e9c09f85f105ca282a020c03b031a00140208ad103a63db493c4041807606347d381d300822b340ad92788083074c197818d0082262414a921a8083074c1a68721202500ee0a1818d0be23fbc01d800b043a261414a8e628077088c0c685f11f4e3fbc01d898512ae01044d0403b831a17c47d38fef000a00ec55b8a0715762acc24b85eb03a60a545bf81e5157e4654558403b8c7e17c40028fa71ec614840c68223048608fc0a18fef048204fc50f83dd00760a4412ecda7042500ee30a803a84874a1c46781070c2a4dca120c29b04822c3c07b8dc484830a6c0c28e4e847f064c8c6827d0c75088e0a1818d0be23d8c28f8fa71fde196411f822308f208a455f8b39145a00e417789a88447088c10e423f831a17c47f7823f001640141ee8ab2847f197c0c685f10cb23fbc0028487086611e421c8107047e392c72f814d1b9908fe4d489a3133a158c800422582ee064207dc28f01f5088e0c685f11fde002c55991250e4a4194991421d831a17c47f7800b140d083e2b385650ac22a2a104c3df07ba28ca0f8c5eb0bde2baa0f1c95712d625944ad85630c16402a020c28f008107761d683a5136506ce4eb899f074e26ba0c6c2790be23d8c2908fa70cb2001431f81b303ba09640c6910b0c761a8c0e38501004209720eec5cd046a1a8c7e5418d83663e4c03581370042185c0c6827500ee121c21e41b384f245ec0ff806b21f506c66ac8df902963a120d7c2d50e421c7c379870506aa054414e415b827e0a3c96140b180e201dc11940679cae39ac2c88e7680b30a5420d404f85d60e1a01ccad7007228fa005c00b0f123dac410913312ad00d630a85f10ab213ac979400b8016013c03380b1006a08e42bf807d0c2a00142f8828f10423e440448b3316723ed47f488210dba1a9436c82f51f220a3c2f8854520ea29f458e810b21b2159c02c847502b500d6033800b000a17c414788211f2200d459e8b3b0c26151483a8183166100d600588210db21b34033804f000a00d459f8fb51fd229fc88e8b20806b002c41086d90d9a3e441478067009e15140d78545051e06c45938617006906c61ef818e806b208436c86cd0d861c147c8828f0be241d459c85591f4e12cc4d481b10c6e108458c80f7099e2d6401a41b1913a183c13482ab056e))) (q (q (ReplayFast.packedGroup 6 0x10603e85f1006a184c31b80870012435401d82af1f9613548418fb5051a00142be85830cda1404066809f20ba0102066ca3316ca2a3c1728b62813f027c4b983fb1521027e61986db20c21d344e08b6f1f522d22043c07d006a184c84185f10c6e3ed40048005247e19cc28f8e9308f2347c21e807302762a4a020c559093601f401a86132106002401d82a30be218fc09785d921760fdc89f40358be200ec146800901d200d407d814520ba01040e98241050e06842fe861502ba2c7a020c5f1028a417401a80e901f617bc004803b051a010451083dd0482404c93585fd21110106020803501d200ec146860903760682020c5f1028a417401a80e901f603dc2f7809f00fa00240438a49145a0f6c2a180cd027e125c16a804107ea17f43838fcb0a563d1a066c3db0be2417451682dd019a297a043c5f1028a417401a80fb01d2027c03e803b051a074c043812b02aa0b741438183167905562f8905d050e2ce2095c3db01ee17bc33e82d9032e13540958b3c810f002401d82a3010d0516004803b054605140438145006a03a403e803b051a05c40aa81d7175e18340cf41d78c2a0b741f98fca833f074c0ae415581d200d407d80f70bde05520b8c0e9028a00d407d80f70bde293c0aacedb26ee1c020a2c09f0ac600d407480fb00760a342f882410bfa3e3a07dc09f001200ec14680fb02e203ec0aa8035013e03a41ed81450c1204fc96981c10f15051607d8145007503ee0aa8009013e03a401a85ef0be225ac4ea89e10a8a0f6c0cb89e90c2a03ea0cbc4970c1a3d141f74155806a00ec004807d01d217bc14682dd02aa25ac4ea89e903a6078a0aac03b0012027c146815502e34c4c4ae415580fa0b7401a803b013e03a42f7828d07b6055493a931312c505563c592d2806b027c01d828d054603a401a825d143503a604f803b054603a456b803b05460b7c505414585be027a074c09f01d2272401d82df12b503a6004803b051a0514074815516d503a601d828d0012051430580e8828b28cc0a28a3e81d3074c14486dd0d020d4206ec6091f3102260e9837f0111027e01d82a3000a002414681710076001403e8009051a027c06e8a45139e2e9407486d920ca1b0c3c884cf030a2e6416e902717390376002803b051a01f4151809f01ba298c89681d303062f0c30a82dd1f96101c5db41838c22057624c838a81bb00ec1468144813f17c451d8b8f1ef241947c88791204e2e0c30a82dd01122dea03ec00900760a8c146800504d20aac0c18653013e03740ae807d02e32bdc0a28ad882bb001401d828d0012027c5b28a3b02ab074c0d0407d8bde05544f58965139e074c1ed82ed092e12644ee807d13c505562f782470d821b247c880e907b6184494b85ba81d33de452240dd9f6a1c3487c80dd13c62e0c5528aed048e469c61940dd89323e144be8a95153a29c412383db0bde432a04fc03b049e0aac134800905460a342f88197013e03740748fb50c261c340ae83db0c2205544b189fd25f2084a0aac5ef09323e14346821312a503a60748a4912ba182c07b8c1125b103a61ee85ef0c223e84360824701d1037604f803b055609a400482a3051a283406e8145143503767da870d02a9027e0cb803b056e0aac151828d01ba027c7da923f02e2160c0e982890dba1a040cf8c3714d1067e10f8ee282e3184c135409f81ba074c0cb803b0306194c00482a3051a067c04f861500fa07c41358add15d60f6c30884971f3d027e0cf80dd03a6065c01d82b7055609f4134800905460a342f8809f07fa091a04fc1d315ba2bcc24c8f850ac229d404f8ae120ba016455f409f95e6108c0b88ac70b0e41ec04f8b8482e30eac1c040dd832e00ec0c1865300120a8c146800502e2075c06e81d30bde4c4c4ea89e903c70f6c877932e83af15142f8861500fa075c4c580fb1395075e0f183db0c22075c24b851125e227820f1c5eb0bde26320ebc1d305da1a344cb808913c105c60cb803b056e0aac134800905460a347da923f0e1a160c0b881d712f6193c4bb897523021264306842307b60bac3b0870b1f9d075e10f8f851866329c4c789cd213e1b620cbc03b055609a4146819703c6075c4e48fb50e1a25cc7c289c083c728fc7da870d13ee3e1451c41d7832e002401d828d03a6075c0d08b6a83af00ec15b82ab04d20a347da923f0e1a160c0eb81e3150d075e0e98545043e3e146198ca716924a3c36d40a5814a2a3a0d0c2890e362a0a0cbc197033f0b7c01d4197801200ec1468145146501f62f884eb00fa3e747c0857f0a45033693a80cc831f26244ad80fb137d060e01d82ab1e1505ee72481591afd0156704805505fd05c64d88f8512e105765218f8513f105564f98f851425032e065807881e706846fa40e588d611a42c1923e81bb0a34125899726262552004c009005100d630585631f1d00a60a18e66801300d400480290c2e00ec15185f1055618dc21980e501ba282c51a8a3f22663ed47f486db13ee341c51740dd801200d406e81631715037601d80290c2e17c4155863708660a8c06e8aca81cb185c2f8803b055618dc21984211f9613540048029000a03cc51d8a350a860392079c6170be200ec1558637086610847e584d5001200a415180050aa203cc5688acb01cb158c1d680e481e700ec01a8009051a208436e869f1e92) (ReplayFast.packedGroup 6 0xb7a075c58323be07c406480a7003e0cfc9b640c38012030c2c480a901b340cc03b82d50465030e05490b9206600242c4841f05aa0b4405680c301b2010406340d9a6124a5424840c38152002420f858921720b448ef824c8183075c74b40bb840640a464f40af83b604fa021c327061100de01b8e8680830c9c2428308806b393418e8dd0801302bc13c80a90452147c05781a900123d8c309852903ba361c85c90410b1207fc31a81c709aa0cac28084af0182010c02082c7043600ec0618127041e16248be828b0db63f148308749006a05242cb876b074e2672020c613015e06a431a832b0082121c9b540098c2602a488882290a5202bc0d481dd2172361c82086410b1202ec0a680c1000a09e4156863501b213540998143046a068c07980091caa087c4b9905f1301036606c82cd01d502ee0a180a92222435415780051b0e410416d845d036502be0548d87015e444410185890452084c06080bb029a05a2057c5890152361c114821301820c8c0a680ed058e04f421e86312082184c32080af078a036c839824a815f0c8c09e80ae81db001415240eb95ea1bac13940c18a5a147c0608373090a347c97d40bb8c261904098810f004603b407580ba829b14b428f814d1a3e06ec133414d890e122c8b04127824e350c742400f865e003a093c1b1029e05340938d1485cf053c0a68d288427050c10942db88b612447ff817a849b121c1804213800a116c73841d99b8e093472241b38152361c88890d50b120f3415781b31e65039e2748e86804b00940734089811214ea054c1430151031e17381d90426164406340bb863e2bd205ac0b501763472063c0c71d2109f600c8384843b48ac1bc40afa3da18bc13e809523b600641f2821d23f102a686a8333090202a4231914f02b102a617f833308fe11e41bc832308c602bc16d82d501520cea19cc3790aba42341ba833905c50cee2208131066612040ac40afa1aa0ccc17f847f08f20de4191846309020b6c7da80af02b10cce19983270b12347c97d838f083e01048ac800508ae05ea199d141083e3ed419991c921aa056208bc117024238a2199c41f04da3ed468f85890466107c0028fb505fe347c234833308ae160c19b832b06e20b6c954433388ae0c02079c0f31c990cb66e781511a7903ce079831d829634fa060c51f264d02de06080b68407080c64f403381a200ca185c01f23c90c1e1838df086130d9c22143079c261644705430395fe2c349368b1086033cd477785911e8505660ac8e4c85ff0bf423c8e7085fb115473841b38366072c8a7817a82b336040ac8e1a8397072c74a42e79f7239fa172d0bf22d10b7e3ba80a70a4a007c9b642dd8a4e0daa16dc379003e0cec1d842d98b92020a135c14d1cc1098672482611cb909360a58d3682db09640b681fe807f160c1cb824c807b00fc01e407780ee09aa16ac07100da1102168c32b0a0a09ae039844082f705ec70c424b9ce6092c72a4267a5f60dca0e5ccfd1b95065e0cb8c81254636fa061c1cb018509860a78d3a84bb300c03e411b8bc61d8408d41dd8c8204c48b841b38b1206cc0ee83ab1331096e18e83008197058c065424f83a6452a10ec21d23b20c7a021c5410a8a28aa01ec0430079075e0eb8db0849b0bfc9b7424b8b2239a20f8c399063a07c2120c40b09a508de293938883e3160c1ce8399067a0bfa060c0c103e102de0f880c5016d0876112819109421762109ce7f1b2e056471341ed9b423a340ac8e2e81f3021c07c40cb83da1b52061c045019502fe05f8f3906163c9a05fc31506123cb2059c0c3016602fc05c8d18816735040598d84818702ec06180b51a35031e6d581591c6501e602280c700f107c673e8d831b2907b626e8baa83c7184492541e18eae164a071c0e307ad048e08f8122816f02dc6c241db89c2135c52d403d807a35da0ecce3b02b236d20ebc1591c6d049e0ac8dba8247048c08b8e1c823304640938db8806300c484741bb8276479a0d5c64108d50686290853106e5067e2c382a880a7182402941979902053c3aa418f96922d3496b8a868307187420e417581220d520b8ce171c8605646be415d83c2076c1a34155a5d626aa0a4c9b10e9a25c20a2c3df20f2413a097c0d1257d04ae23191e082530cbc0d540fb82920f241e58383012a08bc16240e98866173a06cc1a9049902960e982971f0d02260ba818a810f048c09381291ba501f629885290735015606c85a306520f42020c13b087900ee039924e806b278c4b1897b213a26c2002c00500760a341314027a50a273a004c34b12b9001601a808700760abc156807d0c263f2c26a82a30be218dc8a190831f6a002414680050112009c037807309ee10f482e809d028601044ad8545031d010602a8dc1068238fa013c0a5006a01f430990831f9617c431b8fb5001200ec15180050082009c1144089952a2d945688a3b021602243a18b7b05ba2e0a052c035010e00ec156807d0c260a8c2f8863708423ed4004828d000a1954846855d0286394c02a822d16c9015602a80a5143e022458740a5814a27dc0ea820924d502960e9821f01490156505821f14d5009e30985f10c7e194c0848d1f087a13243ba846908aa0cdc29d80270bb2015416883e5019b008400d81d880ab0cdc02a850107360b6c1b083e5004244fa04fc0270a75)) (q (ReplayFast.packedGroup 6 0x2de32082c7057e431c89d91eb0cda0a9c00e819b016e15747f780d58b82020a05bd0c723d600740c580cf217e44ec13b916d0466115c66b835d0245021e067813880fb481c9a5402f828611b401780cf027244ec85f81cd00fa02061578e6680fb157431f8337057e3fbc2e0819f0a7500be0d8802f055611ac2368143054a18fc8b68e710ca207cc12d8170805f11b40d882a501aa050c17e846b08da050c73882a5034245b432881f306d20a94017840f02b100be72b8e5b036a39ac12980a3016e15741a1863f06f6020403e802f255e13f4043407d823205642098417082a01f42ec40d5824e14d4909408780ce021c06a41b188d611b40a182c705363e9c73881f3024e0b4c0d8912e85a713f4168c0671eda398a14dc14302390a0622b8c4a844b089472c427d88b208cc72e418385f2060a12dc41500fa03fa128c3131f9a0a020e6c2a5023906c60e681b10a0d068e14d9114829f39340a78d3e81bf037c49041779242189a07ed2cf272a03f20a8c1770d7e298201bc151006d05de7478ae51d3505461738d4502a23762090c1211c8d04ee2e185d10b961754943411d8466398a055c19b0156068a081c65102060d8422a41038652037c2aa863f023a04ec1e78177020601bc30e80210b42140a08ec3290b3618fc1ac8107250e0224039861d023902660688098844b34c40a88dc28133071c04c41a1820e041403691f282ef04ec06f9070823b0944281407780ee04720a5c29904b5048e6fb8ef11d6a09f208ec123034204746db4087810e05dc79883111e2904866e4814b1a71021e189822481030204043812084670a64119412594164bac50b41219d0204840928dd4844b0c3418a8f1c82ef0c3c18b8f18823308940bb8118859b4bac54c42b3a5d62e32140c313085d09f65ab8d9b14d5071e06882e4811346340e3855b011109ce0c2854b03d109ae30592b0827b0a6409e42678136027490992652572007c00e807100de16ac2ba92550a05070630881c084bb0f0c2ab837484b70a44562425984ea3f7202cc32f00b20a5410e424d8c42091a125c2910bde4d1a108c2910c06084210ec5b1043909165d392eb16d108d66b58f0302a2383a119c291052a2862114d2eb161908762dc85b5043908461ef8211209d01369538961009908769a3844c842f13c400881c50c75084e3c58789222e3672108c5e3268d00b61158fd70ed6065426a802d0741083e1ed915a81b3179c06c420b813a025c069916906ba155c042836e840b470c62f41fd812a0b1a0fdc5250a5a16920f2c1a904b2173431a41dd85ca02720d0c07702463752000c00105a606820edc1db085243720edd32d172107160e2818a83af075c58684291645075e2138423162906fe0028042837710a421389ba81a7034c90990bf06b506e62358f40836726541478968836301d414041a5a70e29820c9c80b05322bf20c3c07126b905ee87d85cd1eed05364058996829309145e7413da622260209dc075266d030627c80c0823f047c4f741338a4a14b42d440f98af20ee407c853481b70f1c06d413184063ffc2d441278af2055a08fd2eb139104662ad85a0822f05641c7846c822b15ec97140c78aae031a087c607256103e60fe839a81e70f7422340eb8aae16a206cc5e91595031e8b585a8818b07540f240c3a262326409f40c189e2483400340bf9d3238440a58d6c817715047b240b983f6081429d40b58be21112051c2f9014502a622b936a813f001422b408f8ba6027a040c11f01f1010612e804080ef047c08c404d8af219da021c6d5242e414a020c5310a520e72016c51f0a4e0842006c16d0325002605480090b12003406c4009801a002409b865d0b1202a485c82d123ba019a015c6590cb616f40df400d801202a411485290c2619040354009a1aa010c006802b0b1202a4004802d06da0d7c02080d100ee08ca01ece9b04d63742006c00d015200ac021803d01520024016800d01763c840bd4043801200b406880a9010239d2020d02903f6085a016c00d001216240158041005a02a43208043229e061c8e48ce723c2082c2e49169226d010e05490b90b120b44063404181523d0201ec03d076e107a01ec491083d00b61b28040805702a46c38009229e05a4006c02b01520ad433a852d0a3e44448ef80090276023c243800d24560dba006c2bb056a0032015c589005602a485c82d123be0934047402b807a02a4114852d0a3e16240048d87005a033c09d816f090e10dc1b7802b012e4ec400f84f715e900ae01e813b0012033c0b780a90b12361c01682290a5a121c88886130566147c1b790b90c3e01341a1825b20664724015403da2760022015c03d086e11cc1838635017e045c79b85f300560b8c0d2827c805b0c9c245916280573bec92e80b9018a365a004d0d50086002405490b92066107c16a802b015a029c2c1830b209100ae0158009083e121c0548168805702a402190330012107c075802d217212441db825b007a4c2408a931508e6162416892ad005603042fa8e99018606e405a878481d704ec8ef821c805b12441db8ffe805700b40158d288087435402140c389c6137c4f240438152002481980c30b1203cc0208043077e03ac8428e7081d7002405480c3217240cc075816881e702a485c80092066030c076cce70b92160c32081f105aa) (ReplayFast.packedGroup 6 0xb3205ecb5b16a64bf45a740b58926118c05c872520ca438c7da8f5b027a0a1203ac085092601d42308463016a3b542fe80bd01de032205ac0bd016a0324892872520ca1272064cb43169a030e1ef8a830c22177493840bda20e434a05aca890a162a1a055ca0113ee4bf44fc4075810a438c03a4085815602d4042849308be43dc05cd0d3224a2d3a05ac0b501560214249845f248a43dc8699125169902d6055808508b6124c07491190176295c028930b016a449434087810f1e030c81a814a816b44140a58b4703122a1a055c0ab016a052205bc62101e502d60558085172a44640748b5d186e1c948328193050902c62ab914c81570214249845f015602c489286810f021922058c0b116a2434c340878121d628fa055c085223203a40558051016a449434087811fe6439c57540ab8156179c89286810f0245e48738af681572e3c2a080aa816b02ac2a38b8081572d4456b90d31f92424a042c45b01560212057c21f03e9021604280af221e2da49768ba6815f02ec9228a61261602bc97a8a4706ae2802057ca9706ae2d9a042c0af010a08b45d440af816202bc340878121d6299452492fd147d02c62ee85e7172502ae017845b092611c40558557000614d42bc914d038e01c2057d12515062daa055d103015e02ac0588563174502be88580af0162158c2b48bc0816340049628b68815f2ea41ef93510e5102ae5d48b9515fa0f7c30885ef0a2e1124385871f038249d45de868b179102a6158863a81470acc530404f93a2013c4f2409d83be254a04dc989246225ca04cc29726810076017913724ca007204bcba7219e2aaa047c49909ba046a044c1590406399a043cb1916a23ff451f4085979e499c5ca4035806a44dc0ac811122ce044a041c15f01f5020697b81ee801b07e4006407f81e2065a03ec549035d01be193848522c901b63e087af27161ee2033c295261900f600a805f020100ee01080010352195c054402f82863152011c2150229008600082a30151007604d82c4801b149c006401b820e00d2006c179015500060a1800d00020af415b806d001a000415882b701a2006c04e80a924823fbc9be812e803700340688001056e050c2368097217e027400e8013003639c41b6829b0c7e3fbc2e080990752161c09740018286399c000800d02860ad41568023008239c40688097013a45b40f9808506d20db401786410cda02642e08021040900be0a1846d08d6028c08e863f1f4e3fbc27e85c11cc600f405c8f6d016200ec06580b502a1008e00682ad056a00ba010cf630465000600681430462019c011804100de0aec14f82770042155c03e92690772000403f846b03561c34038407f816e115a03ec469240e11b2037c14300ce008c01a4041856a0ab40cb4023804600341188143012e02742ab806f00820aec03e863f01aa195a03ec2bb0466337415d8231012e02742ab8cdb01050106118809d0aae45b404b802305820a9431f80830b92080421d81f308da06fc020892080df08c485f8023055a39c4037820b0c7e115a037c5c10cae0a02033c00d00ce0a942aa863f055a08c403f8eb1045601bc21d85c9017a07b2038d2a7066e258407c406f801a019c15285550c7e0ab4118807f1d6208ac0a1846b228606fc06f80bd02e1019e006823100fe00be0d0806e801b019c006802f0286431401a406f828601b60a78e6280cf233c00640238aee15e4236400d801a008c036808f005e019c043406d82860b1c06b82d1030e3e9c08e402380ce0034017814300460a942aa83c108d211b480a92070aee04c415781cb01b61152011c00d058e0afc01080d7004619b40754067801a01b4083402381ae16ac09980c900de01c4236846b07824cac2a982c880430ebc0a1827c801b00340118021005e050c04084550469003603e8023206e431c0668021005e050c0408e6304663db47d3800d0a0e0574033832d1f7a4264057407d804640dc86380cd0c82008401781430aee4d6c2ab807d13b216a41578225046a398c1ac808902ba08ec09240cd80460a7c13b80cd02860bf2066c02f08da01d4235808f016f15747b18fa70b7a170c20e838d04aa4a92047c2af005101d60a181cc8047008401780868043050c7388143005e01fc16382a5058a0084153866b011e115431f807f1d62157408281070046006c03a80a717e24a1c2fb865105c6038c19c408f80fe0b1401082a70cda0b1c152863f028616fc0ab808f25be0e2422a82010b3e0334082408f858e3ac429a914308d2040c7384021828639c4017807f058e023c22a846b1d6204ec23682a52286060c0a1855d066e04140838023004201d4039850503163fac171811706e5023e2358eb1027611b403f82c7054a450c2aa81270a6a0e3420e85bd2035021e0a18034805f023c9878087011e0aac152802f0c82025c04e855d016e0b6433840b7857219040a185291ce20a948b681430ca2026e07f8170811f021c0a18081010e0a948b6802f0c82050c162866d011e027404d806d003604345f880830ca639c2047c1431ce2021c152802f0aba0b1433582a70cda068432081f30ca20d7c0ab80b723a6023c9c88176811f01b48b68143011e17648e78158816f025c0ee801d0936064407e4087834200bc0a180b7010e19041618e710cda4c3c85f809d22d217041028fef0465)))) (q (q (q (ReplayFast.packedGroup 6 0x1b206ac1d50c1a066482240bba6be001405d8993138a183c065c5ef25a902ee9af92eb1312178c24c8005017626ac7f481bb01520f7c7d940bb800a02ea011c55504564c6415390332086482c01140bb86f6180425e80bb202a07ac04e40c593ca4bac4e040c3800a298497589c2817706ec054814525d61db2056c09d015a050c62980bb02aa3fa400481bb1cd902ee1e990cd0a8a256a056c00503aa259c05689a522fe27144c98069851e01a2056cf590e4a02ae8328f5a813b032c4bf8005013a2602053c17304ad026614c8e5c812306a430b827921f618d421a8006811702640d940878bba3902041c479003900fe05680a7003e022c01f407f818639d2029c3db21b2014c385851320f901d600e8479090a10dc21c837d076a18c4162922300ea4c2c15440758c86116a02ac083077a0f2c1e4805503f9013e30292fe803b01d4228807f01be01d4027801d00fe467406289bb26be00141ef8989138a178c99a407f80ea013c00e807f01220014228935f0156036c043409188a24d7c06a8a1e80ff01d4027801d00fe404c392906526be00149919133024901fe0a185550aee4674228863f26be001405d807f01c62b24519829104de02446988d33055634d2071cfdd0e4a41940a7828480ff28f412c8b66803b114400e807f01bf266c00292eb134901fe00e807f018b404c3929065000a4bac991896680ff0cbc4e1854300fe26244ad828f043a093c2b085651382465c4d5407f800a2714999895b137e4c8c30284970bbe1b6c86f875b07be159c4dd90150c9d00760a1845100fe031400e80d5000a02ac06dc1d32556366206acab303a6366436e86811506434c5868fe915fd031603f8143052a074c93c806700b202442a880c526460cbc36d86dd0de61a041a990d30b1a2d2a062c4631ce901fe2288143003a01fc2288005143e0f7405585ef052203547ea8ed525d62a040628b0881ab17f486f40aba5d62af203fc45102860074002807f07ba404c0558ed50bfa092c09240aba026001439290650e3e1b0c38283dd024a03dc2f7824b048e36641f8862109fd01fe002832f024a28ec51e82910bc60a1410e81e30db61b7451990610d02118480a8fe921a642e40c7401d803a01fc50f8005010f4bac514407f852a0a8c731401d810e02ac06d90130e3e1c140d4863f20660a8c99982a7027e007403f829c8157021c809872520ca4c8c893935520261c9483280051eb602aa043c087207a035406dc091035218fc81982a7003a34d206ac209146600149998fd90c2228f409f85df24e1021e1978087224e147c9a980d503a2035c9298b6481af0f7c39440d584b22a3a043ca3b13ee159c9998f5b03aa04fc5b986da809f01d4027808708a24d7c06a92c5133626244ad832f031903564d489c9132e25ac1479330810f021c962845101aa287c7bd82950ccd0356197844b0e4a41949af91331ef6282a043c0d708a2021c51681d307ba4d7c0028afb157e2d0407b8d990ea6058436c91290bfa2ce49748b3c810f035c22890130e3e1c141ee935f000a2bec06a80f707e2021c38f86c314ca093412540d5800a4d7c80987210de60cbc50d80910aa210ac0ba80d515d5035e2288b190aaa28fc9af8059052a074c033803915ae157c6cc821b0bee1b6c2d483a3026903562aa8fa70bee034c14682671a720fac88a40d3a00e48e492a40878122068a027c075009e021a066c005034d02de0e98d98810f114404380b702524b144cd40b7800a26a44f789eb1392404c8cd872513c241947d3828d1ef225aa043c49308a2021c06a8005016e00142b180cd0bfe12c480480d2819b033413a8a2881ab04a404340b7a42e2982043c005034e00140d2849301aa0cbc22587210e3e1bcc36180870bc2466c143813f2666286c3a9824701ee02da043c087147e117c12c8b6a81ab00145c9828714c9034e22480d307be0f7422f8b0c81a7106419040cda24a2c52065d2eb12e503264bf89b501422794201897e8153274497589ba80ab015405440c3a10a05a2017c02f041502f601780d2817700bc94d406b805e01aa05ac02f24bd026e017916e810b00bc29d4075804e013e23d9112804f01d404d8027138e124c2318461136e274c61b871f0e4a0bd4832804f220227b2027cfb51eb62602013c09b00ea116c249846308c2021405d85e70e961adc05a82e10a82013c9858026817726ec06189c4809f02ec2b9912101420ba402786190191013e975804e810b026c249846108c601d48718fb5010a179c05a8c370e4a41942f380bb250a02f2064c57d09a606540ea81f6817b436c4c540bba50a25d205ad285135902164d589bb010a25ca04dc075013627c496289c6813701d404d80b509260f7480285e7017a117c05d40bd93de27542129020817726e461b86810f0243444b540b59392485c4e2409b80ea116c249809b258a026c05a89eb00060a844f08547017601c205ac541016a275405dd0ff08be05342e389b8816b179c942409b939202ec4e1800305424c2c4df854701364464038c02f0aae11c40388337241215e429a80f91f82071c12a82dc80e300bc2ab847100e215e40e38534810b02840ea8b8480eb02142498075016a118c05c872520ca1c7c17a8461048a02f41ef80c9054e3b5438685fd021610141758bc525d62e1a064c0971eb6) (ReplayFast.packedGroup 6 0x18ec01381c900c6006400b93b304f245ac10b82e280570af482b40098c760af424a4007854e0ab415880490012001c00280410056280c002802b0c263ec414989f701de179c89286110c1e1a0405d8781011e438c8ba8a9d014e2a92020c1d51eb61b7434087290b6602b4541912501723fa45b44007800a086c118822f07aa001c0208f5b0dba1a0436d8fc50d66075422591250a263f6c0ca819918262b3c5bc8b8714720a4c6874041805627cc88d8a028057074c0ef872907ba2a62004c009005601bc30d8049056a19042308099028601ac020402b81860a9c004802b059a2aaa015c21b1fd207547ad86db1f8a43945ad92eb169d002601580810186012415382b5048a184408583df001201ec04281db0802025c3859385059901ee2319197003a12140764009805602040618049056a01ec0548009014501ee01580c3010a107c0ed8f3a80570ad415382ad00920204015806f828600347c1803f800239d2015c4631eae01ec8cb809900560b54037803e8103020486a82b502860222040c049055a0ad40658469003a12540a180811eae003490982608103050c15a82a701860ab410d8097010203145468a9f013a084453940c583aa03147ad408181020222065c2a7193e0ad40b48f9b1ce9031636d86d91f8a1b348728b5316b62b14085804e811708cc04540c3854e440c057809c817729c45368e1f1fd229a2057c1d50e5216cc056d37f1eb61ddc36e86450d02081a04dc09b120500fe01f81f080f715dc03d40099fd2118c004400787aa184c00340098012026203dc657258e16f403d40a9877a118c24840a7a17215f412040078352438c0b68635026e001a04cc01d091d023e0de80a680830ab47ab800d24ca0102042c6d525d6002a024c2b1055a0a9c15a808f009202640548085105e4bac40d40a992664bac46a40998092001404c8937106a02160cc856d03aa021204cc299013a0a640ea8099033215b4042c085270a1ada04cc0490f89023e15682b5008a011c073408597da0b1a021c0471a15002e0478b7100162ddc0218563000a2dd40528a348017021436a8605146a074c0058a91202a3b545af861902162dbc1ef828b1b1a1b64365870b21de09943119046801728d40478b7101322d7c7f48f5b00162d1204cca3503a6035a042c08f16e2021456590e31f6a00247f48a91168a07542b380a101320a0c36d8fc5015e28d204cc005243e2dd2047c09916ee023c054921d214626f2054c8c90bba179436a83d516d9026632f8043010a2b2c0d4809916de13b430a90b48133023c4de82990445023e5ba808526be2b2a042c08f16ea02140df408f811e02145bb823901b20a4c284408fa44a021690e808516de126404790151fd22a448668b44811f2d7c0428b6f021628d4147882101aa1b6454886cd1f6a013c36a4085810a2dc430c93791522075490e828b0db61b6436e86cd0d02023c5af8fe9168a4e04198931a811f042c17b804f032a304c36a4085a43a02140028fb516ea48c454840858daa023c548826f010a2dbc26e9062810b08e404290b8811f178c76a90150c322d7c5b78499146a0a3c0f14085800226f2036cfa7027d00860108085164900860108299133900860108b230bba0262010c0a9011e2c9c871802100da151c58e40218042023c59391951602171c58640a9956a0a4c2f480998e822882047c767133900864ce8b1b010a2c940b18459028602647378e49055e03940104085800a08a4591407b82120072036c88107aa0024590406983a601a2006c00d00f601b430c8ed5013a00140ea80a901422e12006c06d000a00348cb81551369003603d800d000a023c53089d7139e109c04293230e224362047c0ad00da186476a808e815b01b42be86191daa027410f854503aa0bec991407b801a030c03686191daa42e42308005015a01ea036c06d000a0312055c4990c1a083c3b5408f815a257a036c00500da259c975895a810b00344b2406d8932003400281d300da02742b6808f010a1544055832f0a39023e006800522fe023c5308993043e0a3c182408fa5d6270c4c4828f166d02160cc89a3134a130c35c928c80db074c3078005202a01b404280a91daa16f480a800d000a0f7c047905d1a9a268c4d2899909ba49b2047c00d000a02ec8bf89c3138a01ec0dd808f131102ee0068005134626944cf8009084e137479f808f09fa4ccc4c240858aa20a9c0e98499001a021405d88030db64c8a05dc56b0ac226cc09589d6810b0cbc80a8499001a00140428a6113a215848484085865e405400680d7139e158426e9201075a0782036ced50b7a4054153860f001a001497580a914c201b44d2834f136a04ac22a8f830caa032c178406da5d600148bf80cb13250036036935f0aaa15dc002863f018a186485c870d1daa02740ea80db0bee037c05d84d50b7e0d8c8fe853704620ab418d800d0cb61d7c04240df93be264c4b38249051e4ed42a581850db613543598f7f0b7d036e002806d018a1c3430c8ed526be15542bb865705960ab42d384d50176264c4b393b513bd02ee05d92eb137d02ee9758989276a256a036c005017601ec03680c98aaa3b5482190330b7a11ec95b406d800a15dc05d807b233a02a491b84bd26be155404e80d5051a3e9c32d8f630b7a056c7ea8faf021211f400e80c909b2)) (q (ReplayFast.packedGroup 6 0x6142a5817d0d2600640f4802580b61aba00cc2ef0032024a005c3dd062e0c440054019851e0cd400c400f894600e400f82d7094600e40128783001e299a012c4a300724bac0028a648047007c0118b19135203dc0b08a2c80474e2c010c4a30071007e1f18abe80330f740e9844e802f450c8d8801c801717ac2c583ec8007000c2c480171632006453c801f00423fa457f80a10046002c1e683ab1b56327c775821f143d008e00b801914f22c6400f80211fd22bfc050919908062c4200fc019219e29e200cc01f00322c3200fc017202a2c6200cc01716320a9c1fc80190c86042c71780e122723e6c01a801e8033006400b8b191f6a2c5458b85dd0006150430183f91a9a002c0eb8bb922f2021c588877d09aa0bd41ff92a080330fe400b8b191f6a2c5415380030e1a2c4426e8302802f01040028b170006158c0528a1e8007005c0028b1516264d7c55980031622006458c826f004629e47c2828f143d008e06480228033005c0028040802f006458a8017242e2c6200bc003162200b453c856d162600948ce8b0d02160e4c015874315fe0ba426a8463077a005a016c00316222c4c012803d16320a9c8ce8d4d161a2bfc83f802c8033009458b800316221264589803d163200647da9195161e29e40198afe807b000c58890270f123dac58b90e91335009658b845320622c6473880251f3638d45864025a02a02bc53c40039626009401e8b190006010690b8b14807b00f430e887910fa467400593791fd20bcc53c8aff02ca2c3a01ec03d163218645868ab300062c549bc8a790216013c3658f6b21b644cc0068b16807b000c58a803d162e2c3455985e31eb900f65868ab3000615d42aa803d143e01040ab8fc10b4a086c58784d5011901064cd83bd15fe15bc06e403d961a266c58a800b083e000479e4025962600949af8b16804b06a4012861d039e40e45874025961a000c58a85dd035200f458c8619039e2c3c2a380251fbd00f67f38b14804b190c00186191faa002c20f845303ae3cea001c4ed044e304c2eb8b17007a2c649118c890082000c8ca8b0d15fe0cc40218ab30352103423f91e3004a16aa021c293098e4132020c03d1632488c1138b170bae47a410c8b0f00822acc2a3917700ca287a020c5d70c2a13b40d4840d0c6a102c1368d1f04f60fa201ec227162e287c2eb91e90432127c587401f934e00344d440138026007a017c01301210076009801c8033004c1ea4015870a004e63e805f00ba004c0b78018802700bc01e847d002a004c0a08e70807b004c00a81411ce900ce2a390cc805f31f400cc045003100ae30781990da1009e56992ab05e2009c57c802b1ebe196a015c99300562b9c0138af9005e1b542288ad3157a404c03e84c6805f050c4c98473007d00ae0138af91f4e0a341318ad2804f440c4c9401f88fa020a007c54d001d005e0fd913c80234d3c32b40098b461252001c4330c2e000c1d985c3044218ec00485ab07920f2c04a4009802210cc001863b0392185c1d985c3044209fc00e839f0011004621980030c760af421980030b56120c01e4003800a000c88c82a480070044001845b0866005c0af8494802f000c22d8017086600442418054802f10cc00b84f909f613b418c848f072a18f200bc3bd263d0046001805109aa10cc021919d0022011c30b804b083a0f6422f84ed002e21dc44486071f85005e2198003233a014426a8011008e185c025841d07b213b47ec87210d0214ac3c7902711aa3b1c48b4011913a23b49c5892c8007010400b80110786000c00f86170c56009c01984710925009e2ab8579016a14d200fc017004e0f0c2c2802b033a007a015c02b002e00441e180b10006033c024847d08be01349318237005d0136278825f01820c940968744809300ac013803d8086057a015c027078600ac020800300e2124c019c017002205ac06784f909f64ec2015c557078602c4013848d059e08341e18027091a01042384027802e004427d84f9087201e43168003013610cc02080270dca00cc29a847102d1009e0208017002213ec27c843900f210cc21083c31aaa11c401388c11146014c453402780963bea00cc04702b1001e30980070875005e1e180b10b0a187c01380410056057c00884f1047a187c2c283c30162009c020802b08fa00646aa803d23e2031c00b8c7d057605ec1198e5e802f00f402580450f72005c3d9402b8786007c2498d55007a00ac3dc87c50f66043c3ec402b87860114059804700ee35541a1858908e611c463e83f90055010630985770876001c9a44027802213c411e83c30162000c219862b090e01ac23c8faf009a02fc9858585002213c426a83c301620274020802700e901064f889d3136e0d244f3402b824209440ec40278fa21eec3e287c10f721ecc2f280aa803f009c24a401780ae32341f58dac8023005c0af9307078607ec008825d00be018403193b2802f4c1c1e181fb0022097424a8439086e005c03093b2802f4c1c1e18011092a10dc0fd825d0aae0dbc068838503864844171801f1f550046008863b078609fc01540118786155c2d29307087210dc23c8231076a08bc0208019002e00f49d9916b05c600440c581e5055a051c7324041886e10e498385570b4a072431793b322d60ed413c8019002e07148fc402ba60e155c2d2802b0b0a) (ReplayFast.packedGroup 4 0x423422a80170026001401385f70ab228f44b3800f81a603dc6e64009800a00a4004800f047e28a2007c00907ba00a400281d3001e00344ef89ef092e17ac176400f83a600241ee80050042009c177800f166900860148020801300a400289c516fa492451e800900430a8c01040098012009a014c005005600a44e28295147900ae4ef8295027d00a600284970bd600a41478295004e00349af89ef16fe2982014c00512ce28a403e9012804b00144da800d13de09ac4e24023852a0082003d36b0046001c012822b046200a4070807e805300a40118007004a3c8478782ad006d00a60038e75004b004c01d4015a6d6004c889400983a602dc3418272800f001c0118231045e00a4004809f002900761ee8212802b008c0148231045e002401281b88013005400e80090c7500a613c82b7005100961188005005e00ac15b8024805700140119303058208c401782a480530014012c08b0041008e15a80288043050c731401f8686115200cc0012225002e010800b132e01a44b5400b8286008400593570032008c07b82ef0486007c5274023803200849758005004d007e2288e7080334d5c0a182a51cc5003e7ec871b1b31002e011801f094600e4007889b112e28b42a58185051e074c00580251a1e059c0db801901ea079a00cc1d3051e))) (q (q (ReplayFast.packedGroup 3 0x6b40428009023e4bac005853f09c2177c24b88eb147e074c14a860505121b6c36c86dd0a561ccc3b1869f094e12a4314868f07c20c3c0bf818104d209c40ff803101e2054a004c005001245fc0078f5700320024002917f004e00344e2802513de182c00e9135002d003e0078005001245fc013828d001a27bc4e280250c16215400e80179fda02749688a60801f0024002917f02864dac228803e8013001400493330ab217dc8468455004e004c00b80210052269400780028053074c0029333004e3e9c146802924f22712014c1d30bee15640028d9900b2019c36d855f043604d41d1858d02ae2982010c0092666) (ReplayFast.packedGroup 2 0x4007c45126d50006006917f094600240028001217213f40a1800f09c239da007d0b925d62e0c26c8e72800f128c003800380124bac0014007801a001c2bb81570aaa169c194935f000a18fc91b8001217200447dd850302860abc03980bd0035002e007935f0015003e0668005034a001400581a90546)) (q (ReplayFast.packedGroup 1 0x600080070016000c007800d000a0062005c2a300da008c0064007800a069c0078001000e4ccc0028019023d001e00492eb1701000600580070006) (ReplayFast.packedGroup 0 0x50c7388003000239c2001c0131ce9000622b8009242e0054000801f26d5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25352 : (runProg 6 (evenMask 217) (s25352,get4 s25352 0) p25352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h29 h45 h46 h47 h64 h78 h79 h86 h91 h93 h96 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u45 (R u29 (R u15 Z615 15) 29) 45)
  have u31 := (R u29 (R u27 (R u15 Z1565 15) 27) 29)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u25 := (R u57 (R u29 (R u27 Z1248 27) 29) 57)
  have good : Claims4 f s25352 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4182 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1161,(R Z5070 u86 86),Z1161,Z1161⟩,⟨(R Z2212 u47 47),(R (R Z6098 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3001 57),(R (R (R Z7144 u31 31) u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4480,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1444 u91 91),Z5255,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2487,Z6372,Z2487,Z2487⟩,⟨Z3337,Z7439,Z3337,Z3337⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4614,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1816,Z5654,Z1816,Z1816⟩,⟨Z2715,(R Z6678 u47 47),Z2715,Z2715⟩,⟨Z3707,(R Z7759 u46 46),Z3707,Z3707⟩⟩,⟨⟨Z877,(R Z4782 u78 78),Z877,Z877⟩,⟨(R Z1998 u47 47),(R Z5778 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2845 117),(R (R (R Z6931 u13 13) u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4220,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1203 u32 32),(R Z5129 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,(R Z6170 u13 13),Z2242,Z2242⟩,⟨Z3062,Z7205,Z3062,Z3062⟩⟩,⟨⟨(R u15 Z301 15),(R Z4514 u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1520,Z5300,Z1520,Z1520⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6450,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3458,Z7494,Z3458,Z3458⟩⟩,⟨⟨(R u4 Z560 4),Z4683,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u68 Z1857 68),Z5676,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),Z6734,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3738,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3738,Z3738⟩⟩,⟨⟨(R Z968 u91 91),(R Z4843 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2029,Z5811,Z2029,Z2029⟩,⟨Z2901,(R (R (R Z7008 u31 31) u64 64) u128 128),Z2901,Z2901⟩,(R (R Z3979 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4272,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1305,(R Z5159 u86 86),Z1305,Z1305⟩,⟨(R Z2292 u106 106),(R Z6254 u13 13),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7297 u13 13),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4552,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5363 u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2634,Z6514,Z2634,Z2634⟩,⟨Z3563,(R (R (R Z7538 u31 31) u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4717,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1919 u109 109),Z5706,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2755 53),Z6787,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3789,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3789,Z3789⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4863 u78 78) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2066,Z5864,Z2066,Z2066⟩,⟨(R u121 Z2932 121),(R Z7056 u13 13),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4302,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u27 Z1349 27),(R Z5187 u86 86),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2433,(R Z6314 u31 31),Z2433,Z2433⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7360 u13 13),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4581 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1761,Z5402,Z1761,Z1761⟩,⟨Z2677,(R (R (R Z6598 u31 31) u64 64) u128 128),Z2677,Z2677⟩,⟨Z3613,(R Z7658 u31 31),Z3613,Z3613⟩⟩,⟨⟨Z758,(R (R Z4762 u78 78) u86 86),Z758,Z758⟩,⟨Z1961,(R Z5755 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2807 53),(R Z6854 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3835⟩,⟨⟨Z1093,(R Z4893 u78 78),Z1093,Z1093⟩,⟨(R u57 (R u45 Z2100 45) 57),Z6002,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u57 Z2949 57),(R Z7091 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4141 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4187 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1166,(R Z5077 u86 86),Z1166,Z1166⟩,⟨Z2217,Z6118,Z2217,Z2217⟩,⟨(R u57 Z3011 57),(R Z7160 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4496,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R u29 (R (R Z1472 u13 13) u25 25) 29) u61 61),Z5259,(R (R u29 (R (R Z1472 u13 13) u25 25) 29) u61 61),(R (R u29 (R (R Z1472 u13 13) u25 25) 29) u61 61)⟩,⟨Z2495,(R (R Z6400 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3353,(R Z7453 u31 31),Z3353,Z3353⟩⟩,⟨⟨Z493,Z4620,Z493,Z493⟩,⟨(R u4 Z1825 4),Z5660,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3713,(R (R Z7773 u31 31) u47 47),Z3713,Z3713⟩⟩,⟨⟨Z899,(R (R Z4789 u78 78) u106 106),Z899,Z899⟩,⟨Z2005,(R Z5782 u106 106),Z2005,Z2005⟩,⟨Z2859,(R Z6950 u31 31),Z2859,Z2859⟩,Z3882⟩⟩,⟨⟨⟨Z35,Z4237,Z35,Z35⟩,⟨(R u96 Z1216 96),(R Z5135 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2254,Z6186,Z2254,Z2254⟩,⟨(R Z3074 u64 64),(R (R Z7247 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z329 u79 79),Z4526,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u93 93),Z5307,(R (R (R Z1605 u79 79) u91 91) u93 93),(R (R (R Z1605 u79 79) u91 91) u93 93)⟩,⟨Z2582,Z6462,Z2582,Z2582⟩,⟨Z3471,(R Z7508 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z566 4),Z4689,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1863 68),Z5687,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3758,(R Z7824 u47 47),Z3758,Z3758⟩⟩,⟨⟨(R u4 Z976 4),(R Z4848 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2035,Z5816,Z2035,Z2035⟩,⟨(R Z2909 u128 128),(R (R Z7021 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4278,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1312 u25 25),(R Z5164 u86 86),(R Z1312 u25 25),(R Z1312 u25 25)⟩,⟨(R (R (R (R u45 (R Z2318 u13 13) 45) u46 46) u47 47) u61 61),(R Z6274 u13 13),(R (R (R (R u45 (R Z2318 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2318 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7303 u13 13) u46 46),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4564 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u1 Z1663 1),(R Z5373 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R (R Z6530 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3570,Z7576,Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4726,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1937,(R Z5712 u106 106),Z1937,Z1937⟩,⟨(R u53 Z2759 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3800⟩,⟨⟨(R u68 Z1013 68),(R (R Z4867 u78 78) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2073,Z5868,Z2073,Z2073⟩,⟨(R u121 Z2936 121),(R Z7063 u13 13),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4038 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4308,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1394,Z5197,Z1394,Z1394⟩,⟨(R (R Z2449 u79 79) u109 109),Z6330,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R Z7385 u13 13) u47 47),(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4586 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1765,Z5406,Z1765,Z1765⟩,⟨Z2693,Z6630,Z2693,Z2693⟩,⟨Z3642,(R (R Z7672 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4766 u78 78) u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1968,(R Z5759 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2817 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3841⟩,⟨⟨Z1101,(R Z4897 u78 78),Z1101,Z1101⟩,⟨Z2145,Z6022,Z2145,Z2145⟩,⟨(R u57 Z2953 57),Z7100,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4149 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4206,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1177,(R Z5082 u86 86),Z1177,Z1177⟩,⟨Z2224,(R Z6133 u31 31),Z2224,Z2224⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z248,Z4502,Z248,Z248⟩,⟨(R u29 Z1506 29),(R Z5270 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2504 u128 128),Z6422,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3373,(R (R Z7478 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4666,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u4 Z1834 4),(R Z5667 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3722,(R (R (R Z7796 u31 31) u64 64) u128 128),Z3722,Z3722⟩⟩,⟨⟨(R Z915 u86 86),(R Z4795 u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2014,(R Z5786 u106 106),Z2014,Z2014⟩,⟨Z2878,Z6965,Z2878,Z2878⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4245,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z1228 96),(R Z5142 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2268,(R Z6218 u46 46),Z2268,Z2268⟩,⟨Z3098,Z7276,Z3098,Z3098⟩⟩,⟨⟨Z334,Z4537,Z334,Z334⟩,⟨(R u96 Z1637 96),Z5352,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2606,Z6474,Z2606,Z2606⟩,⟨Z3530,(R Z7522 u31 31),Z3530,Z3530⟩⟩,⟨⟨(R u68 Z581 68),Z4698,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5693,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u117 Z2747 117),(R Z6768 u13 13),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3776,Z7835,Z3776,Z3776⟩⟩,⟨⟨(R u4 Z984 4),(R Z4854 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2053,Z5849,Z2053,Z2053⟩,⟨(R u57 Z2916 57),(R Z7034 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4005 u78 78)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4290,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1328,(R Z5178 u86 86),Z1328,Z1328⟩,⟨Z2388,(R Z6286 u13 13),Z2388,Z2388⟩,⟨Z3203,(R (R (R Z7319 u13 13) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u68 Z372 68),(R Z4569 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u65 Z1700 65),(R Z5378 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,Z6542,Z2663,Z2663⟩,⟨Z3579,(R Z7597 u31 31),Z3579,Z3579⟩⟩,⟨⟨Z669,Z4732,Z669,Z669⟩,⟨Z1947,(R Z5716 u106 106),Z1947,Z1947⟩,⟨(R u53 Z2763 53),Z6823,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3808⟩,⟨⟨(R u53 Z1027 53),(R Z4873 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2079,Z5954,Z2079,Z2079⟩,⟨(R u121 Z2940 121),(R (R (R Z7067 u13 13) u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4312,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u27 Z1404 27),Z5204,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z6348 u64 64) u128 128),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R Z3259 u128 128),(R (R (R (R Z7394 u13 13) u46 46) u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z440,Z4598,Z440,Z440⟩,⟨Z1797,Z5410,Z1797,Z1797⟩,⟨Z2703,(R (R Z6652 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3674,(R Z7693 u46 46),Z3674,Z3674⟩⟩,⟨⟨(R u1 Z814 1),(R Z4773 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1972,(R Z5770 u106 106),Z1972,Z1972⟩,⟨(R u53 Z2821 53),Z6895,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3861⟩,⟨⟨Z1135,(R Z4903 u78 78),Z1135,Z1135⟩,⟨(R Z2159 u46 46),(R Z6038 u13 13),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2973 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4166 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4214 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1181,(R Z5086 u86 86),Z1181,Z1181⟩,⟨Z2237,Z6150,Z2237,Z2237⟩,⟨(R u121 Z3036 121),(R (R Z7184 u13 13) u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z277 u86 86),Z4510,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u29 Z1510 29),(R Z5275 u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6440 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z551 4),Z4677,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1848 68),(R Z5671 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),Z6716,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3732,Z7806,Z3732,Z3732⟩⟩,⟨⟨(R u27 Z935 27),(R Z4838 u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z2025,Z5803,Z2025,Z2025⟩,⟨(R Z2883 u64 64),(R (R Z6991 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3967⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4250,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1288,(R (R Z5152 u86 86) u106 106),Z1288,Z1288⟩,⟨Z2287,(R Z6234 u13 13),Z2287,Z2287⟩,⟨Z3102,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u4 Z341 4),Z4546,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1644 96),Z5358,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2610,Z6494,Z2610,Z2610⟩,⟨Z3539,(R Z7531 u31 31),Z3539,Z3539⟩⟩,⟨⟨(R u68 Z589 68),Z4706,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u117 Z1903 117),Z5697,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R Z6774 u13 13),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3783,(R (R Z7842 u64 64) u128 128),Z3783,Z3783⟩⟩,⟨⟨(R u4 Z990 4),(R Z4858 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2059,Z5860,Z2059,Z2059⟩,⟨(R u57 Z2926 57),Z7048,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4012 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4296,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1337,(R Z5182 u86 86),Z1337,Z1337⟩,⟨(R (R Z2398 u78 78) u109 109),Z6298,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3207 u128 128),(R Z7343 u13 13),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4574 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1735,Z5386,Z1735,Z1735⟩,⟨Z2668,Z6562,Z2668,Z2668⟩,⟨Z3593,Z7644,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4757 u78 78) u86 86),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1952,Z5748,Z1952,Z1952⟩,⟨(R u117 Z2784 117),(R Z6845 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3827⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R Z4886 u78 78),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨(R u121 Z2945 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4473 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1433 96),(R Z5248 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2481,Z6364,Z2481,Z2481⟩,⟨Z3321,(R Z7402 u31 31),Z3321,Z3321⟩⟩,⟨⟨Z461,Z4606,Z461,Z461⟩,⟨Z1808,Z5415,Z1808,Z1808⟩,⟨Z2709,Z6666,Z2709,Z2709⟩,⟨Z3683,(R Z7733 u31 31),Z3683,Z3683⟩⟩,⟨⟨(R u65 Z849 65),(R Z4778 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1976,(R Z5774 u106 106),Z1976,Z1976⟩,⟨(R u117 Z2835 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3874⟩,⟨⟨Z1156,(R Z5064 u86 86),Z1156,Z1156⟩,⟨Z2189,Z6077,Z2189,Z2189⟩,⟨(R u121 Z2979 121),(R Z7134 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4174 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4184 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1163,(R Z5071 u86 86),Z1163,Z1163⟩,⟨(R Z2214 u47 47),(R (R Z6100 u64 64) u128 128),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3002 57),(R (R Z7151 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4489,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u31 31) u61 61),Z5256,(R (R (R u29 (R Z1469 u25 25) 29) u31 31) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u31 31) u61 61)⟩,⟨Z2489,Z6382,Z2489,Z2489⟩,⟨Z3341,(R (R Z7443 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R Z490 u106 106),Z4616,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1817,Z5657,Z1817,Z1817⟩,⟨Z2716,Z6682,Z2716,Z2716⟩,⟨Z3708,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3708,Z3708⟩⟩,⟨⟨Z879,(R Z4783 u78 78),Z879,Z879⟩,⟨Z2000,(R Z5779 u106 106),Z2000,Z2000⟩,⟨(R u117 Z2846 117),Z6934,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4229,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1207 u32 32),(R Z5132 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2243,Z6174,Z2243,Z2243⟩,⟨Z3068,(R (R Z7214 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨Z304,(R Z4516 u106 106),Z304,Z304⟩,⟨(R u96 Z1539 96),Z5302,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2560,Z6454,Z2560,Z2560⟩,⟨Z3462,(R (R Z7500 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u4 Z561 4),Z4685,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1859 68),Z5677,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),Z6736,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3739,(R (R Z7817 u64 64) u128 128),Z3739,Z3739⟩⟩,⟨⟨(R Z969 u91 91),(R Z4845 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2030,Z5812,Z2030,Z2030⟩,⟨Z2904,Z7010,Z2904,Z2904⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4273 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1308,(R Z5160 u86 86),Z1308,Z1308⟩,⟨Z2293,(R (R Z6258 u13 13) u31 31),Z2293,Z2293⟩,⟨Z3158,(R (R Z7298 u13 13) u31 31),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z352 4),(R Z4553 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5370,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2635,(R Z6518 u46 46),Z2635,Z2635⟩,⟨Z3566,(R (R Z7556 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),Z4718,(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1924,(R Z5708 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2756 53),(R Z6790 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3792,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3792,Z3792⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4864 u78 78) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2070,Z5865,Z2070,Z2070⟩,⟨(R u121 Z2933 121),(R Z7057 u13 13),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4029 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4303,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u31 31),(R Z5189 u86 86),(R (R u27 (R Z1363 u25 25) 27) u31 31),(R (R u27 (R Z1363 u25 25) 27) u31 31)⟩,⟨Z2435,Z6318,Z2435,Z2435⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z7361 u13 13) u64 64) u128 128),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4582 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1762 u106 106),Z5403,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2683,(R (R (R Z6600 u31 31) u64 64) u128 128),Z2683,Z2683⟩,⟨Z3620,(R (R (R Z7659 u31 31) u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4763 u78 78) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1963,(R Z5756 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2808 53),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3837⟩,⟨⟨Z1098,(R Z4894 u78 78),Z1098,Z1098⟩,⟨(R u121 Z2123 121),Z6006,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4142 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4188 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1169,(R (R Z5078 u86 86) u106 106),Z1169,Z1169⟩,⟨Z2220,Z6122,Z2220,Z2220⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7162 u64 64) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4497,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R (R u29 (R (R Z1473 u13 13) u25 25) 29) u31 31) u61 61),Z5263,(R (R (R u29 (R (R Z1473 u13 13) u25 25) 29) u31 31) u61 61),(R (R (R u29 (R (R Z1473 u13 13) u25 25) 29) u31 31) u61 61)⟩,⟨Z2498,Z6410,Z2498,Z2498⟩,⟨Z3355,(R Z7459 u31 31),Z3355,Z3355⟩⟩,⟨⟨(R u27 (R u15 Z512 15) 27),Z4650,(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,⟨(R u4 Z1828 4),Z5662,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3718,(R (R (R (R Z7793 u31 31) u46 46) u64 64) u128 128),Z3718,Z3718⟩⟩,⟨⟨(R Z911 u86 86),(R Z4790 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2007,(R Z5783 u106 106),Z2007,Z2007⟩,⟨Z2865,Z6953,Z2865,Z2865⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4238,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 Z1217 96),(R Z5136 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2264,Z6194,Z2264,Z2264⟩,⟨Z3086,(R (R Z7256 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z330,Z4529,Z330,Z330⟩,⟨(R u96 Z1633 96),Z5310,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2583,Z6466,Z2583,Z2583⟩,⟨Z3491,(R (R Z7511 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u68 Z574 68),Z4690,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u68 Z1864 68),Z5688,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),(R Z6748 u13 13),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3761,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3761,Z3761⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4849 u78 78) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2038,Z5838,Z2038,Z2038⟩,⟨(R Z2910 u128 128),(R (R Z7026 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4286,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1313 u25 25),(R Z5172 u86 86),(R Z1313 u25 25),(R Z1313 u25 25)⟩,⟨(R (R (R (R u45 (R Z2319 u13 13) 45) u46 46) u47 47) u61 61),(R (R Z6278 u13 13) u46 46),(R (R (R (R u45 (R Z2319 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2319 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z7304 u13 13) u47 47),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4565 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u65 Z1689 65),(R Z5375 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,(R (R Z6532 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3574,Z7589,Z3574,Z3574⟩⟩,⟨⟨Z663,Z4728,Z663,Z663⟩,⟨Z1943,(R Z5713 u106 106),Z1943,Z1943⟩,⟨(R u53 Z2760 53),Z6808,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3801⟩,⟨⟨(R u68 Z1015 68),(R Z4870 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2076,Z5870,Z2076,Z2076⟩,⟨(R u121 Z2937 121),(R (R Z7064 u13 13) u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4039 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4309,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u27 Z1396 27),(R Z5198 u106 106),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z6334 u46 46),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3256,(R (R (R Z7387 u13 13) u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z427 65),(R Z4587 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1782,Z5407,Z1782,Z1782⟩,⟨Z2694,Z6634,Z2694,Z2694⟩,⟨Z3644,(R (R Z7677 u64 64) u128 128),Z3644,Z3644⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4767 u78 78) u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1969,(R Z5760 u106 106),Z1969,Z1969⟩,⟨(R u53 Z2818 53),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3854⟩,⟨⟨Z1129,(R Z4900 u78 78),Z1129,Z1129⟩,⟨Z2151,(R (R Z6026 u64 64) u128 128),Z2151,Z2151⟩,⟨(R u57 Z2954 57),(R (R Z7106 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4150 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4209,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1178,(R Z5083 u86 86),Z1178,Z1178⟩,⟨Z2228,Z6140,Z2228,Z2228⟩,⟨(R u121 Z3026 121),(R (R Z7172 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z250,Z4505,Z250,Z250⟩,⟨(R u29 Z1507 29),(R Z5271 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2505 u128 128),Z6425,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3375,(R (R Z7482 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4670,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u4 Z1836 4),(R Z5668 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3725,(R Z7800 u47 47),Z3725,Z3725⟩⟩,⟨⟨(R Z916 u86 86),(R Z4796 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2021,(R Z5787 u106 106),Z2021,Z2021⟩,⟨(R Z2880 u64 64),(R (R Z6970 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3930⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4246,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1231 u86 86),(R (R Z5148 u86 86) u106 106),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2274,(R Z6224 u47 47),Z2274,Z2274⟩,⟨(R Z3099 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),Z4538,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1638 96),(R Z5353 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2607,(R Z6478 u46 46),Z2607,Z2607⟩,⟨Z3531,Z7523,Z3531,Z3531⟩⟩,⟨⟨(R u68 Z583 68),Z4700,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5694,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u117 Z2748 117),(R Z6769 u13 13),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3778,(R (R Z7837 u46 46) u47 47),Z3778,Z3778⟩⟩,⟨⟨(R u4 Z986 4),(R Z4855 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2055,Z5855,Z2055,Z2055⟩,⟨(R u57 Z2917 57),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4291,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1329,(R Z5179 u86 86),Z1329,Z1329⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R (R Z6289 u13 13) u64 64) u128 128),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3204,(R (R Z7339 u13 13) u46 46),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z373 68),(R Z4570 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1712,(R Z5379 u106 106),Z1712,Z1712⟩,⟨Z2665,Z6546,Z2665,Z2665⟩,⟨Z3583,(R Z7603 u31 31),Z3583,Z3583⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R Z4751 u78 78) u86 86),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨(R Z1948 u46 46),Z5723,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2780 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3809⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),(R Z4874 u78 78),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨Z2080,Z5958,Z2080,Z2080⟩,⟨(R u121 Z2941 121),Z7071,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4045 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4469,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1420 u32 32),Z5206,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2454,Z6350,Z2454,Z2454⟩,⟨(R Z3260 u128 128),(R (R Z7395 u13 13) u47 47),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z446,Z4599,Z446,Z446⟩,⟨Z1799,Z5411,Z1799,Z1799⟩,⟨Z2704,Z6654,Z2704,Z2704⟩,⟨Z3675,(R (R Z7696 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4774 u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1973,(R Z5771 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2822 53),(R Z6898 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3866⟩,⟨⟨(R Z1151 u31 31),(R Z5057 u86 86),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2160,Z6042,Z2160,Z2160⟩,⟨(R u121 Z2974 121),Z7123,(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4169 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4216 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1182,(R Z5087 u86 86),Z1182,Z1182⟩,⟨Z2238,Z6162,Z2238,Z2238⟩,⟨(R u121 Z3037 121),(R (R (R Z7187 u13 13) u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4511,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1517,(R Z5276 u106 106),Z1517,Z1517⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6442,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3451,(R (R Z7488 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u4 Z554 4),Z4678,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1851 68),Z5673,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),Z6725,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3733,(R (R Z7807 u64 64) u128 128),Z3733,Z3733⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4839 u78 78) u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2026,Z5804,Z2026,Z2026⟩,⟨Z2891,(R Z6997 u46 46),Z2891,Z2891⟩,Z3970⟩⟩,⟨⟨⟨Z88,Z4252,Z88,Z88⟩,⟨Z1299,(R (R Z5153 u86 86) u106 106),Z1299,Z1299⟩,⟨(R Z2289 u106 106),(R Z6242 u13 13),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3103 u128 128),(R (R Z7292 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z4548,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1646 96),Z5359,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2611,(R Z6498 u31 31),Z2611,Z2611⟩,⟨Z3540,(R Z7533 u31 31),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z590 68),Z4708,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u117 Z1907 117),Z5698,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),(R (R Z6775 u13 13) u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3784,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3784,Z3784⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4859 u78 78) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2062,Z5861,Z2062,Z2062⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u61 61),(R Z7050 u47 47),(R (R u57 (R Z2929 u25 25) 57) u61 61),(R (R u57 (R Z2929 u25 25) 57) u61 61)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4297,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1338,(R Z5184 u86 86),Z1338,Z1338⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6302,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3208 u128 128),(R (R (R Z7352 u13 13) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z384,(R Z4577 u106 106),Z384,Z384⟩,⟨Z1744,Z5387,Z1744,Z1744⟩,⟨Z2669,(R (R Z6566 u64 64) u128 128),Z2669,Z2669⟩,⟨Z3594,(R Z7648 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R (R (R u15 (R Z728 u13 13) 15) u31 31) u47 47),(R (R (R Z4758 u78 78) u86 86) u106 106),(R (R (R u15 (R Z728 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z728 u13 13) 15) u31 31) u47 47)⟩,⟨Z1954,Z5750,Z1954,Z1954⟩,⟨(R u117 Z2785 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3829⟩,⟨⟨Z1087,(R Z4889 u78 78),Z1087,Z1087⟩,⟨(R u57 Z2086 57),Z5986,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2946,Z7085,Z2946,Z2946⟩,(R Z4121 u86 86)⟩⟩,⟨⟨⟨Z175,(R Z4474 u106 106),Z175,Z175⟩,⟨Z1436,Z5251,Z1436,Z1436⟩,⟨Z2482,(R Z6366 u31 31),Z2482,Z2482⟩,⟨Z3331,(R Z7414 u31 31),Z3331,Z3331⟩⟩,⟨⟨Z462,Z4609,Z462,Z462⟩,⟨Z1813,Z5416,Z1813,Z1813⟩,⟨Z2710,(R (R Z6670 u64 64) u128 128),Z2710,Z2710⟩,⟨Z3684,(R Z7744 u46 46),Z3684,Z3684⟩⟩,⟨⟨(R u65 Z854 65),(R Z4779 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,(R Z5775 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2836 117),(R Z6917 u13 13),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3875⟩,⟨⟨Z1157,(R Z5067 u86 86),Z1157,Z1157⟩,⟨Z2198,Z6078,Z2198,Z2198⟩,⟨(R u121 Z2981 121),(R (R Z7136 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4177 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4185 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1164,(R Z5072 u86 86),Z1164,Z1164⟩,⟨(R Z2215 u47 47),(R Z6106 u13 13),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7155 u47 47),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4490,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R (R u29 (R (R Z1470 u13 13) u25 25) 29) u31 31) u61 61),Z5257,(R (R (R u29 (R (R Z1470 u13 13) u25 25) 29) u31 31) u61 61),(R (R (R u29 (R (R Z1470 u13 13) u25 25) 29) u31 31) u61 61)⟩,⟨Z2491,Z6394,Z2491,Z2491⟩,⟨Z3351,(R Z7450 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4617,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1818,Z5658,Z1818,Z1818⟩,⟨Z2717,(R (R Z6686 u64 64) u128 128),Z2717,Z2717⟩,⟨Z3710,(R (R Z7768 u64 64) u128 128),Z3710,Z3710⟩⟩,⟨⟨Z882,(R Z4787 u78 78),Z882,Z882⟩,⟨(R Z2001 u47 47),(R Z5780 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2847 117),Z6940,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4230,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1208 u32 32),(R Z5133 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2245,Z6178,Z2245,Z2245⟩,⟨Z3072,Z7220,Z3072,Z3072⟩⟩,⟨⟨Z317,Z4518,Z317,Z317⟩,⟨(R (R (R Z1551 u78 78) u86 86) u93 93),Z5303,(R (R (R Z1551 u78 78) u86 86) u93 93),(R (R (R Z1551 u78 78) u86 86) u93 93)⟩,⟨Z2576,Z6456,Z2576,Z2576⟩,⟨Z3465,(R Z7503 u31 31),Z3465,Z3465⟩⟩,⟨⟨(R u4 Z563 4),Z4686,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1860 68),Z5678,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),Z6742,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3741,Z7821,Z3741,Z3741⟩⟩,⟨⟨Z970,(R Z4846 u78 78),Z970,Z970⟩,⟨Z2032,Z5813,Z2032,Z2032⟩,⟨(R Z2906 u128 128),(R Z7013 u47 47),(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4274 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1310 u25 25),(R Z5161 u86 86),(R Z1310 u25 25),(R Z1310 u25 25)⟩,⟨(R Z2294 u106 106),(R Z6266 u13 13),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z7301 u13 13),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4554 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5371,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2639,(R Z6524 u47 47),Z2639,Z2639⟩,⟨Z3568,(R (R Z7560 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),Z4721,(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1928,(R Z5710 u106 106),Z1928,Z1928⟩,⟨(R u53 Z2757 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3797,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3797,Z3797⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4865 u78 78) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2071,Z5866,Z2071,Z2071⟩,⟨(R u121 Z2934 121),(R Z7058 u13 13),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4305,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u31 31),(R Z5191 u86 86),(R (R u27 (R Z1364 u25 25) 27) u31 31),(R (R u27 (R Z1364 u25 25) 27) u31 31)⟩,⟨Z2444,Z6322,Z2444,Z2444⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R Z7367 u13 13) u31 31) u47 47),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4583 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1763 u106 106),Z5404,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2690,(R (R Z6626 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3633,Z7661,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4764 u78 78) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1965,(R Z5757 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2809 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3839⟩,⟨⟨Z1099,(R Z4895 u78 78),Z1099,Z1099⟩,⟨(R (R Z2131 u106 106) u109 109),Z6010,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2951 57),Z7097,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4145 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4190,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1172,(R Z5079 u86 86),Z1172,Z1172⟩,⟨Z2221,Z6126,Z2221,Z2221⟩,⟨(R u57 Z3013 57),(R (R Z7166 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z228,Z4498,Z228,Z228⟩,⟨Z1500,Z5266,Z1500,Z1500⟩,⟨(R Z2501 u128 128),(R Z6416 u31 31),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3357,(R (R (R Z7460 u31 31) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4652,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u4 Z1831 4),(R Z5663 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3719,(R (R Z7794 u31 31) u47 47),Z3719,Z3719⟩⟩,⟨⟨(R Z913 u86 86),(R Z4793 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2008,(R Z5784 u106 106),Z2008,Z2008⟩,⟨Z2869,(R (R Z6958 u64 64) u128 128),Z2869,Z2869⟩,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4242,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1218,(R Z5137 u86 86),Z1218,Z1218⟩,⟨Z2266,Z6206,Z2266,Z2266⟩,⟨Z3092,(R Z7260 u31 31),Z3092,Z3092⟩⟩,⟨⟨(R Z332 u79 79),Z4530,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u96 Z1634 96),Z5311,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2585,Z6469,Z2585,Z2585⟩,⟨Z3496,Z7512,Z3496,Z3496⟩⟩,⟨⟨(R u68 Z577 68),Z4692,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u53 Z1874 53),Z5689,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),(R Z6764 u13 13),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3763,(R (R Z7832 u64 64) u128 128),Z3763,Z3763⟩⟩,⟨⟨(R u4 Z980 4),(R Z4850 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2044,Z5842,Z2044,Z2044⟩,⟨(R Z2911 u128 128),(R Z7028 u47 47),(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R Z4001 u78 78)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4288,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1319,(R Z5175 u86 86),Z1319,Z1319⟩,⟨(R (R (R u45 (R Z2320 u13 13) 45) u46 46) u61 61),(R (R Z6281 u13 13) u47 47),(R (R (R u45 (R Z2320 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2320 u13 13) 45) u46 46) u61 61)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R (R Z7306 u13 13) u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4566 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u65 Z1694 65),(R Z5376 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,(R Z6534 u31 31),Z2660,Z2660⟩,⟨Z3575,(R Z7593 u46 46),Z3575,Z3575⟩⟩,⟨⟨Z664,Z4729,Z664,Z664⟩,⟨(R Z1945 u46 46),(R Z5714 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2761 53),Z6812,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3803⟩,⟨⟨(R u68 Z1016 68),(R Z4871 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2077,Z5871,Z2077,Z2077⟩,⟨(R u121 Z2938 121),(R (R Z7065 u13 13) u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4041 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4310,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u27 Z1397 27),Z5199,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2451 u79 79) u109 109),Z6342,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3257,(R (R (R Z7391 u13 13) u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z428 65),(R Z4588 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1787,Z5408,Z1787,Z1787⟩,⟨Z2697,Z6646,Z2697,Z2697⟩,⟨Z3651,(R Z7683 u46 46),Z3651,Z3651⟩⟩,⟨⟨(R u96 Z804 96),(R Z4768 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1970,(R Z5768 u106 106),Z1970,Z1970⟩,⟨(R u53 Z2819 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3859⟩,⟨⟨Z1130,(R Z4901 u78 78),Z1130,Z1130⟩,⟨(R Z2157 u46 46),(R (R Z6028 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2955 57),Z7112,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4154 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4210,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1179,(R Z5084 u86 86),Z1179,Z1179⟩,⟨Z2233,Z6142,Z2233,Z2233⟩,⟨(R u121 Z3027 121),(R Z7176 u13 13),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z251,Z4506,Z251,Z251⟩,⟨(R u29 Z1508 29),(R Z5273 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2506 u128 128),Z6426,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3385,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z546,Z4674,Z546,Z546⟩,⟨(R u4 Z1837 4),(R Z5669 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),Z6713,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3727,Z7803,Z3727,Z3727⟩⟩,⟨⟨Z917,(R Z4797 u78 78),Z917,Z917⟩,⟨Z2023,(R Z5788 u106 106),Z2023,Z2023⟩,⟨(R Z2881 u64 64),Z6976,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z3934 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4248,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1270 121),(R (R Z5150 u86 86) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2278,(R (R Z6230 u64 64) u128 128),Z2278,Z2278⟩,⟨(R Z3100 u128 128),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u4 Z339 4),Z4542,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1640 96),Z5354,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2608,(R (R Z6490 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3534,(R Z7527 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R u68 Z586 68),Z4702,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5695,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u117 Z2749 117),(R (R Z6770 u13 13) u31 31),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3780,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3780,Z3780⟩⟩,⟨⟨(R u4 Z987 4),(R Z4856 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2056,Z5856,Z2056,Z2056⟩,⟨(R u57 Z2920 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4009 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4292,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1335,(R Z5180 u86 86),Z1335,Z1335⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z6290 u13 13) u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3205 u128 128),(R (R Z7340 u13 13) u47 47),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4572 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1729,(R Z5380 u106 106),Z1729,Z1729⟩,⟨Z2666,Z6550,Z2666,Z2666⟩,⟨Z3589,(R (R Z7632 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R (R Z4752 u78 78) u86 86),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R Z1949 u46 46),Z5741,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2781 117),Z6833,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3823⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),(R Z4875 u78 78),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z2081,Z5962,Z2081,Z2081⟩,⟨(R u121 Z2942 121),Z7077,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4470,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1431 96),Z5207,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2472,Z6358,Z2472,Z2472⟩,⟨(R Z3261 u128 128),(R (R (R (R Z7396 u13 13) u47 47) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z456,Z4602,Z456,Z456⟩,⟨Z1803,Z5412,Z1803,Z1803⟩,⟨Z2706,(R Z6658 u46 46),Z2706,Z2706⟩,⟨Z3677,(R Z7699 u31 31),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z843 65),(R Z4775 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1974,(R Z5772 u106 106),Z1974,Z1974⟩,⟨(R u117 Z2833 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3868⟩,⟨⟨(R Z1153 u31 31),(R Z5061 u86 86),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2161 u46 46),Z6054,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2976 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R Z4170 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4217,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1185,(R Z5127 u86 86),Z1185,Z1185⟩,⟨Z2239,(R (R Z6166 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u121 Z3039 121),Z7197,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4512,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1518,Z5281,Z1518,Z1518⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6446 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3454,Z7491,Z3454,Z3454⟩⟩,⟨⟨(R u4 Z555 4),Z4681,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1853 68),Z5674,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6730 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3735,Z7810,Z3735,Z3735⟩⟩,⟨⟨Z966,(R Z4840 u78 78),Z966,Z966⟩,⟨Z2027,Z5807,Z2027,Z2027⟩,⟨Z2895,(R (R Z7000 u64 64) u128 128),Z2895,Z2895⟩,(R (R Z3977 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4265,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1300,(R (R Z5154 u86 86) u106 106),Z1300,Z1300⟩,⟨(R Z2290 u106 106),(R Z6246 u13 13),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3104 u128 128),(R Z7294 u13 13),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4549,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1649 96),Z5360,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2613,Z6506,Z2613,Z2613⟩,⟨Z3547,(R (R Z7536 u31 31) u47 47),Z3547,Z3547⟩⟩,⟨⟨(R u68 Z592 68),Z4713,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u117 Z1909 117),Z5701,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2753,(R Z6777 u13 13),Z2753,Z2753⟩,⟨Z3786,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3786,Z3786⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4861 u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2064,Z5862,Z2064,Z2064⟩,⟨(R u121 Z2930 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4022 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4298,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1339,(R Z5185 u86 86),Z1339,Z1339⟩,⟨(R (R Z2400 u78 78) u106 106),Z6306,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3209,(R (R Z7358 u13 13) u46 46),Z3209,Z3209⟩⟩,⟨⟨Z387,(R Z4578 u106 106),Z387,Z387⟩,⟨Z1750,Z5389,Z1750,Z1750⟩,⟨Z2671,(R (R Z6568 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3595,(R (R Z7651 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R (R (R u15 (R Z729 u13 13) 15) u31 31) u47 47),(R (R Z4759 u78 78) u86 86),(R (R (R u15 (R Z729 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z729 u13 13) 15) u31 31) u47 47)⟩,⟨Z1957,Z5752,Z1957,Z1957⟩,⟨(R u117 Z2787 117),(R Z6848 u31 31),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3830⟩,⟨⟨Z1088,(R Z4890 u78 78),Z1088,Z1088⟩,⟨(R u57 (R u45 Z2089 45) 57),Z5990,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u57 Z2947 57),(R Z7086 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4122 u86 86)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4475 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1438 96),Z5252,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2484,(R Z6368 u31 31),Z2484,Z2484⟩,⟨Z3333,Z7428,Z3333,Z3333⟩⟩,⟨⟨Z464,Z4610,Z464,Z464⟩,⟨Z1814,Z5417,Z1814,Z1814⟩,⟨Z2713,(R (R Z6672 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3691,(R (R Z7747 u64 64) u128 128),Z3691,Z3691⟩⟩,⟨⟨Z859,(R Z4780 u78 78),Z859,Z859⟩,⟨Z1984,(R Z5776 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2843 117),(R (R Z6923 u13 13) u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3876⟩,⟨⟨Z1158,(R Z5068 u86 86),Z1158,Z1158⟩,⟨Z2204,(R Z6086 u46 46),Z2204,Z2204⟩,⟨Z2999,(R Z7137 u31 31),Z2999,Z2999⟩,(R Z4178 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4186 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1165,(R Z5076 u86 86),Z1165,Z1165⟩,⟨Z2216,Z6114,Z2216,Z2216⟩,⟨(R u57 Z3010 57),(R (R Z7157 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4494,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),(R Z5258 u106 106),(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61)⟩,⟨Z2493,(R (R Z6398 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3352,(R (R Z7452 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4618,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u4 Z1822 4),Z5659,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2718,(R (R Z6688 u64 64) u128 128),Z2718,Z2718⟩,⟨Z3712,(R Z7771 u31 31),Z3712,Z3712⟩⟩,⟨⟨Z887,(R Z4788 u78 78),Z887,Z887⟩,⟨(R Z2003 u47 47),(R Z5781 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2848 117),Z6946,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4234,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 Z1213 96),(R Z5134 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2248,Z6182,Z2248,Z2248⟩,⟨(R Z3073 u64 64),(R (R Z7237 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z328 u79 79),Z4520,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1588 96),Z5305,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2581,(R Z6457 u31 31),Z2581,Z2581⟩,⟨Z3467,Z7506,Z3467,Z3467⟩⟩,⟨⟨(R u4 Z564 4),Z4688,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1862 68),Z5679,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),(R Z6744 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3756,(R (R Z7822 u64 64) u128 128),Z3756,Z3756⟩⟩,⟨⟨(R u4 Z973 4),(R Z4847 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2033,Z5814,Z2033,Z2033⟩,⟨(R Z2907 u128 128),(R (R Z7015 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R Z3985 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4277,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1311 u25 25),(R Z5162 u86 86),(R Z1311 u25 25),(R Z1311 u25 25)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z6270 u13 13),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7302 u13 13),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4562 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5372,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2649,Z6526,Z2649,Z2649⟩,⟨Z3569,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z4722,(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z1931,(R Z5711 u106 106),Z1931,Z1931⟩,⟨(R u53 Z2758 53),Z6800,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3799⟩,⟨⟨(R u68 Z1012 68),(R (R Z4866 u78 78) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2072,Z5867,Z2072,Z2072⟩,⟨(R u121 Z2935 121),(R Z7062 u13 13),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4037 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4306,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R u27 (R Z1367 u25 25) 27) u31 31),(R Z5192 u86 86),(R (R u27 (R Z1367 u25 25) 27) u31 31),(R (R u27 (R Z1367 u25 25) 27) u31 31)⟩,⟨(R Z2448 u109 109),Z6326,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z7369 u13 13) u31 31) u64 64) u128 128),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4585 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1764 u106 106),Z5405,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2692,(R (R Z6628 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3641,(R Z7663 u46 46),Z3641,Z3641⟩⟩,⟨⟨Z773,(R (R Z4765 u78 78) u86 86),Z773,Z773⟩,⟨Z1966,(R Z5758 u106 106),Z1966,Z1966⟩,⟨(R u53 Z2810 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3840⟩,⟨⟨Z1100,(R Z4896 u78 78),Z1100,Z1100⟩,⟨Z2140,(R Z6018 u47 47),Z2140,Z2140⟩,⟨(R u57 Z2952 57),(R Z7098 u31 31),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4146 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4192,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1176,(R Z5081 u86 86),Z1176,Z1176⟩,⟨Z2222,Z6130,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z243,Z4501,Z243,Z243⟩,⟨(R u29 Z1505 29),(R Z5268 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2503 u128 128),Z6418,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3359,(R (R Z7467 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z543 u91 91),Z4658,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5666 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3721,(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),Z3721,Z3721⟩⟩,⟨⟨Z914,(R Z4794 u78 78),Z914,Z914⟩,⟨Z2012,(R Z5785 u106 106),Z2012,Z2012⟩,⟨Z2871,(R Z6962 u31 31),Z2871,Z2871⟩,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4244,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 Z1226 96),(R (R Z5138 u86 86) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2267,Z6210,Z2267,Z2267⟩,⟨Z3094,(R (R (R Z7264 u31 31) u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R Z333 u79 79),Z4534,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u96 Z1635 96),Z5312,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2602,Z6470,Z2602,Z2602⟩,⟨Z3527,(R (R Z7521 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u68 Z580 68),Z4694,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5692,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2745 117),(R Z6767 u13 13),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3775,(R Z7834 u47 47),Z3775,Z3775⟩⟩,⟨⟨(R u4 Z982 4),(R Z4852 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2052,Z5846,Z2052,Z2052⟩,⟨(R u57 Z2914 57),(R (R Z7030 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4289,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1326,(R Z5177 u86 86),Z1326,Z1326⟩,⟨(R (R (R u45 (R Z2321 u13 13) 45) u47 47) u61 61),(R (R Z6284 u13 13) u47 47),(R (R (R u45 (R Z2321 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2321 u13 13) 45) u47 47) u61 61)⟩,⟨Z3202,(R Z7310 u13 13),Z3202,Z3202⟩⟩,⟨⟨(R u68 Z371 68),(R Z4567 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u65 Z1698 65),(R Z5377 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2661,Z6538,Z2661,Z2661⟩,⟨Z3577,(R (R Z7596 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z666,Z4730,Z666,Z666⟩,⟨(R Z1946 u46 46),(R Z5715 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2762 53),Z6821,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3806⟩,⟨⟨Z1023,(R Z4872 u78 78),Z1023,Z1023⟩,⟨Z2078,Z5872,Z2078,Z2078⟩,⟨(R u121 Z2939 121),(R Z7066 u13 13),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4311,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u27 Z1398 27),Z5203,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2452 u79 79),(R (R Z6346 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R Z3258 u128 128),(R (R (R Z7392 u13 13) u46 46) u47 47),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z436,Z4597,Z436,Z436⟩,⟨Z1789,Z5409,Z1789,Z1789⟩,⟨Z2699,(R (R Z6650 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3671,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4772 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1971,(R Z5769 u106 106),Z1971,Z1971⟩,⟨(R u53 Z2820 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3860⟩,⟨⟨Z1132,(R Z4902 u78 78),Z1132,Z1132⟩,⟨(R Z2158 u46 46),Z6030,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2956 57),(R Z7114 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4165 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4213 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1180,(R Z5085 u86 86),Z1180,Z1180⟩,⟨Z2234,Z6146,Z2234,Z2234⟩,⟨(R u121 Z3028 121),(R (R Z7179 u13 13) u31 31),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4509,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u29 Z1509 29),(R Z5274 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6430,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R Z7486 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z548 4),Z4676,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1838 4),(R Z5670 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2731 53),(R Z6715 u13 13),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3729,(R Z7805 u47 47),Z3729,Z3729⟩⟩,⟨⟨(R u27 Z932 27),(R Z4798 u78 78),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z2024,Z5802,Z2024,Z2024⟩,⟨Z2882,(R (R Z6981 u64 64) u128 128),Z2882,Z2882⟩,Z3966⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4249,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z5151 u86 86) u106 106),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2285,(R (R Z6232 u64 64) u128 128),Z2285,Z2285⟩,⟨(R Z3101 u128 128),(R Z7290 u47 47),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z340 4),Z4545,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1643 96),Z5357,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2609,(R (R Z6492 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3538,(R (R Z7530 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u68 Z587 68),Z4704,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u117 Z1900 117),Z5696,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2750 117),(R Z6773 u13 13),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3782,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3782,Z3782⟩⟩,⟨⟨(R u4 Z989 4),(R Z4857 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2058,Z5859,Z2058,Z2058⟩,⟨(R u57 Z2921 57),Z7038,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4010 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4294,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1336,(R Z5181 u86 86),Z1336,Z1336⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6294,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3206 u128 128),(R (R (R Z7342 u13 13) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4573 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1734,(R Z5381 u106 106),Z1734,Z1734⟩,⟨Z2667,(R Z6554 u46 46),Z2667,Z2667⟩,⟨Z3591,(R (R Z7642 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R (R Z4756 u78 78) u86 86),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R Z1950 u46 46),Z5747,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2782 117),Z6840,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3826⟩,⟨⟨(R u117 Z1062 117),(R Z4885 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2082,(R Z5966 u13 13),Z2082,Z2082⟩,⟨(R u121 Z2943 121),(R Z7079 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4047 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4472,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1432 96),Z5247,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6362,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3263,(R (R (R Z7397 u13 13) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z459,Z4605,Z459,Z459⟩,⟨Z1805,Z5414,Z1805,Z1805⟩,⟨Z2707,(R Z6662 u47 47),Z2707,Z2707⟩,⟨Z3682,(R (R (R Z7704 u31 31) u64 64) u128 128),Z3682,Z3682⟩⟩,⟨⟨(R u65 Z845 65),(R Z4777 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1975,(R Z5773 u106 106),Z1975,Z1975⟩,⟨(R u117 Z2834 117),Z6910,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3873⟩,⟨⟨(R Z1155 u31 31),(R (R Z5063 u86 86) u106 106),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2162 u46 46),Z6062,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2977 121),(R Z7133 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4172 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4218,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1186,(R (R Z5128 u86 86) u106 106),Z1186,Z1186⟩,⟨Z2240,(R (R Z6168 u64 64) u128 128),Z2240,Z2240⟩,⟨Z3052,(R Z7199 u47 47),Z3052,Z3052⟩⟩,⟨⟨Z281,(R Z4513 u106 106),Z281,Z281⟩,⟨Z1519,Z5283,Z1519,Z1519⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6448 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3456,(R Z7492 u31 31),Z3456,Z3456⟩⟩,⟨⟨(R u4 Z557 4),Z4682,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1854 68),Z5675,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),(R Z6732 u13 13),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3737,(R (R Z7811 u64 64) u128 128),Z3737,Z3737⟩⟩,⟨⟨(R Z967 u91 91),(R Z4842 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2028,Z5808,Z2028,Z2028⟩,⟨Z2897,(R Z7007 u31 31),Z2897,Z2897⟩,(R (R Z3978 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4270,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1302,(R (R Z5156 u86 86) u106 106),Z1302,Z1302⟩,⟨(R Z2291 u106 106),(R Z6250 u13 13),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7295 u13 13),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4550,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5362,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2623,Z6510,Z2623,Z2623⟩,⟨Z3550,(R Z7537 u31 31),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z4714,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u117 Z1913 117),Z5704,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2754 53),(R (R (R Z6778 u13 13) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3787,(R (R Z7848 u64 64) u128 128),Z3787,Z3787⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4862 u78 78) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2065,Z5863,Z2065,Z2065⟩,⟨(R u121 Z2931 121),(R Z7053 u13 13),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4301,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1340,(R Z5186 u86 86),Z1340,Z1340⟩,⟨Z2432,Z6310,Z2432,Z2432⟩,⟨Z3211,(R (R Z7359 u13 13) u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z389 1),(R Z4579 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1760 u106 106),Z5400,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2672,(R Z6578 u31 31),Z2672,Z2672⟩,⟨Z3596,(R Z7652 u31 31),Z3596,Z3596⟩⟩,⟨⟨(R (R (R u15 (R Z731 u13 13) 15) u31 31) u47 47),(R (R Z4761 u78 78) u86 86),(R (R (R u15 (R Z731 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z731 u13 13) 15) u31 31) u47 47)⟩,⟨Z1959,(R Z5754 u106 106),Z1959,Z1959⟩,⟨Z2806,(R Z6850 u31 31),Z2806,Z2806⟩,Z3833⟩,⟨⟨Z1090,(R Z4891 u78 78),Z1090,Z1090⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6000,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u57 Z2948 57),Z7087,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4478,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1439 96),Z5254,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2485,Z6370,Z2485,Z2485⟩,⟨Z3335,(R (R Z7433 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R Z487 u78 78),Z4613,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1815,(R Z5653 u106 106),Z1815,Z1815⟩,⟨Z2714,(R Z6674 u46 46),Z2714,Z2714⟩,⟨Z3696,(R (R Z7758 u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨Z864,(R Z4781 u78 78),Z864,Z864⟩,⟨Z1990,(R Z5777 u106 106),Z1990,Z1990⟩,⟨(R u117 Z2844 117),(R (R Z6928 u13 13) u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3877⟩,⟨⟨Z1160,(R Z5069 u86 86),Z1160,Z1160⟩,⟨(R Z2210 u47 47),Z6094,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3000 57),(R Z7143 u31 31),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4181 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25352 ok25352)
