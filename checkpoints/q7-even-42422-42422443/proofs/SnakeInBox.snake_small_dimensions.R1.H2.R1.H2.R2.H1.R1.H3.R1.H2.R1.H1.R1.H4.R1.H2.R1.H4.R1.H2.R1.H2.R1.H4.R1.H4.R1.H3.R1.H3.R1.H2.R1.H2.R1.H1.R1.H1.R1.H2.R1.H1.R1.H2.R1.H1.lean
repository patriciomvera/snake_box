import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s29485 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 1153025970560024632) (lf 90117)) (node (lf 15637749925) (lf 12482723886) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921925) (lf 981883682867068980) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927759) (lf 140752723509296) (lf 7449927759) (lf 7449927759))) (node (node (lf 5033385995) (lf 17046741118) (lf 5033385995) (lf 5033385995)) (node (lf 3959857203) (lf 138552290541646) (lf 3959857203) (lf 3959857203)) (node (lf 114912858316945) (lf 8412697184591615311930) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121131061) (lf 990899679556829196) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 1026920779524898870) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 9297996777246626889772) (lf 8120639541) (lf 8120639541)) (node (lf 8523604059) (lf 1144052852273938516) (lf 8523604059) (lf 8523604059)) (node (lf 141304291885296) (lf 7674674279463350894614) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 120957017735308) (lf 131950455947348) (lf 120957017735308) (lf 120957017735308)) (node (lf 13624729795) (lf 5772050478) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738601) (lf 1022407285298987028) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424567) (lf 7674638258362913259556) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3424633) (lf 990900782423916606) (lf 1204363)) (node (lf 3020251173) (lf 12080283700) (lf 3020251173) (lf 3020251173)) (node (lf 121510062301381) (lf 837769591886659638) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488242360368) (lf 118760007295038) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11610988683) (lf 1144008872278605868) (lf 11610988683) (lf 11610988683)) (node (lf 3557187621) (lf 17046683734) (lf 3557187621) (lf 3557187621)) (node (lf 6107586627) (lf 981896874993287244) (lf 6107586627) (lf 6107586627)) (node (lf 8523800663) (lf 990883187016384526) (lf 8523800663) (lf 8523800663))) (node (node (lf 100615582834835) (lf 981886982274367546) (lf 100615582834835) (lf 100615582834835)) (node (lf 1126004372998078634) (lf 1144008871808499756) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 23623090208) (lf 8486529214475047567450) (lf 23623090208) (lf 23623090208)) (node (lf 3211529) (lf 1153049058022850582) (lf 3211529) (lf 3211529))) (node (node (lf 55528894275619) (lf 1035947770123173978) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 1144039658134208558) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 1022425977131155478) (lf 892971) (lf 892971)) (node (lf 3260743) (lf 7674638259462424887334) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 3441023) (lf 999917877820375110) (lf 1105927)) (node (lf 1062946280693907596) (lf 126456051843126) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535523106831) (lf 100063611895862) (lf 44535523106831) (lf 44535523106831)) (node (lf 8892402629997261095088) (lf 14765719651) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214731791) (lf 138547525812270) (lf 2214731791) (lf 2214731791)) (node (lf 1098977826827436180) (lf 138554572243056) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12618104422856248672278) (lf 9371981929517390020684) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072827) (lf 1044953870336065550) (lf 2072827) (lf 2072827))) (node (node (lf 10805780629) (lf 981896877879017548) (lf 10805780629) (lf 10805780629)) (node (lf 1564735) (lf 1144008871808794668) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 1135032458745413732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277077) (lf 1153012774809681952) (lf 3277077) (lf 3277077))) (node (node (lf 8412526040113556504708) (lf 126452897874022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 837768492375031860) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 124809066577952) (lf 1859787) (lf 1859787)) (node (lf 3424597) (lf 999917875672891430) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1187973) (lf 1106004) (lf 17181671640) (lf 1187973)) (node (lf 62125695688745) (lf 113263388508236) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781587041621250719886) (lf 8043699252721969889338) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007251) (lf 6493974566855176880140) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 1035926877187244037) (lf 11879587985) (lf 11879587985)) (node (lf 135802505339063) (lf 810742496564248620) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510733373595) (lf 125351037157460) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093884496544365527102) (lf 1153022669609173012) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14698373275) (lf 981897977524863054) (lf 14698373275) (lf 14698373275)) (node (lf 516153) (lf 100063611633710) (lf 516153) (lf 516153)) (node (lf 128108608413863) (lf 1022418279878557708) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 972881983854592032) (lf 3309861) (lf 3309861))) (node (node (lf 1384489) (lf 11543101484) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 8412643138097551884340) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 1022418281623388198) (lf 7315497005) (lf 7315497005)) (node (lf 3375457) (lf 1153030368069730352) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155659) (lf 3408241) (lf 990906279579484216) (lf 155659)) (node (lf 1400875) (lf 704558) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 8855464075059188760628) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449731119) (lf 1022431476971077688) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 810742499852582956) (lf 13624254603) (lf 13624254603)) (node (lf 3691405331) (lf 15301640276) (lf 3691405331) (lf 3691405331)) (node (lf 132505178579089) (lf 8486529196882861523002) (lf 132505178579089) (lf 132505178579089)) (node (lf 7852564565) (lf 999917873928060940) (lf 7852564565) (lf 7852564565))) (node (node (lf 1220629) (lf 100064484589622) (lf 1220629) (lf 1220629)) (node (lf 101717107974297) (lf 8043699245025388494892) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232909938767) (lf 119854821228630) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249042672) (lf 7674701301061115166742) (lf 17249042672) (lf 17249042672))) (node (node (lf 270361) (lf 119855827861590) (lf 270361) (lf 270361)) (node (lf 1613893) (lf 125351037157422) (lf 1613893) (lf 1613893)) (node (lf 128108608659625) (lf 1022421578950361108) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522875) (lf 8560081973902582349860) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3539321) (lf 120960776126526) (lf 1597587)) (node (lf 3020201997) (lf 126455917625396) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323533) (lf 9371783759039157452854) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419363505) (lf 1022431477776384068) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13758734477) (lf 100064618266670) (lf 13758734477) (lf 13758734477)) (node (lf 3825639445) (lf 14630715482) (lf 3825639445) (lf 3825639445)) (node (lf 119860928987282) (lf 8412697194487219961932) (lf 119860928987282) (lf 119860928987282)) (node (lf 17114783975) (lf 972874286065123342) (lf 17114783975) (lf 17114783975))) (node (node (lf 100065692762246) (lf 1080966174076698682) (lf 100065692762246) (lf 100065692762246)) (node (lf 9224227823600260169882) (lf 94566053756972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827491) (lf 9371972930014716657754) (lf 827491) (lf 827491)) (node (lf 3326217) (lf 999917874867585050) (lf 3326217) (lf 3326217))) (node (node (lf 88255274378863047984037892) (lf 1035953265466703877) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 1144046255204073518) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 1022418280818081818) (lf 909355) (lf 909355)) (node (lf 3440973) (lf 7674674288259443916838) (lf 3440973) (lf 3440973)))) (node (node (node (lf 581639) (lf 125353386082309) (lf 1153043563685855302) (lf 581639)) (node (lf 26941189349391) (lf 139650191573046) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465414) (lf 981884782378696758) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974965) (lf 127558584303720) (lf 974965) (lf 974965))) (node (node (lf 3288473613) (lf 837768495663366196) (lf 3288473613) (lf 3288473613)) (node (lf 31339772796951) (lf 139654889193596) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777816) (lf 1144026463994839116) (lf 1777816) (lf 1777816)) (node (lf 2072701) (lf 1153043559927758862) (lf 2072701) (lf 2072701))) (node (node (lf 14563942553) (lf 1035940071326973957) (lf 14563942553) (lf 14563942553)) (node (lf 4228309039) (lf 918833285130780718) (lf 4228309039) (lf 4228309039)) (node (lf 128108474179749) (lf 9372026979807314968678) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211543) (lf 972874287273082912) (lf 3211543) (lf 3211543))) (node (node (lf 56628540137507) (lf 1144040758115811430) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490512069) (lf 9297996781644673400884) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 140752723378208) (lf 1663147) (lf 1663147)) (node (lf 3359063) (lf 7305739412282139934768) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1253521) (lf 15301910628) (lf 140752388325470) (lf 1253521)) (node (lf 7583703057) (lf 125358016593996) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 918836586618650682) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 7231862344203410636812) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 1080962875676033076) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 8486313016404165951532) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 119854821228628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358887647) (lf 1044953870738718740) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805797013) (lf 113258758340686) (lf 10805797013) (lf 10805797013)) (node (lf 4228325409) (lf 102260353220654) (lf 4228325409) (lf 4228325409)) (node (lf 9076843046387410583718) (lf 124809066414092) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260711) (lf 972886381901168672) (lf 3260711) (lf 3260711))) (node (node (lf 7046766631) (lf 112161729380396) (lf 7046766631) (lf 7046766631)) (node (lf 6107521035) (lf 1026919677798547508) (lf 6107521035) (lf 6107521035)) (node (lf 16175177901) (lf 1022425978204897318) (lf 16175177901) (lf 16175177901)) (node (lf 3490145) (lf 1153035865627951152) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3506545) (lf 999917876880851000) (lf 548883)) (node (lf 3154468875) (lf 16107044910) (lf 3154468875) (lf 3154468875)) (node (lf 12249124497688531386380) (lf 1035926878395613236) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114718439) (lf 120958627897400) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476885643) (lf 927836090298646572) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 16912449620) (lf 12148170915) (lf 12148170915)) (node (lf 1080978823360118928) (lf 8855473085556978401338) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16980549813) (lf 6493974567954688507918) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182981044251920580612) (lf 1144014369970962486) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717040758936) (lf 918828890037256236) (lf 101717040758936) (lf 101717040758936)) (node (lf 140202699612367) (lf 1080989262411497558) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227907) (lf 972886381230080022) (lf 3227907) (lf 3227907))) (node (node (lf 87650737709102135901454371) (lf 8926462038) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 97926090784102505085681668) (lf 139646433148974) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1080992019110461608) (lf 124809066479636) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3547567) (lf 1153030367264423972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3391869) (lf 999920076306759742) (lf 106501)) (node (lf 95119232770189) (lf 139650057355316) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 918834387595395126) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303419347121) (lf 140752723673156) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9961448974183116652550) (lf 8926167086) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740181) (lf 131956697071716) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531287650685304852) (lf 9371927886321861476428) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 13872496543863466164280) (lf 1153022669206519822) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825410071) (lf 1135009369605242938) (lf 3825410071) (lf 3825410071)) (node (lf 3959857197) (lf 981879284820557868) (lf 3959857197) (lf 3959857197)) (node (lf 1876195) (lf 1144034160576233562) (lf 1876195) (lf 1876195)) (node (lf 3260685) (lf 8191093047033168429088) (lf 3260685) (lf 3260685))) (node (node (lf 99517413499043) (lf 1080989263955099748) (lf 99517413499043) (lf 99517413499043)) (node (lf 927851487757353094) (lf 7527091336166825705524) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288176133264657432618) (lf 1022408385615937568) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359055) (lf 7674701309857208188966) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1630343) (lf 12080685108) (lf 1044953874765250640) (lf 1630343)) (node (lf 25841409253391) (lf 12482953274) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609573945547) (lf 9371972910223507357750) (lf 122609573945547) (lf 122609573945547)) (node (lf 974931) (lf 140752723886174) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 98964972666932) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 981879282806931500) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 8855419053356566134862) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975724) (lf 972865490374623252) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 50031738707987) (lf 112159112495180) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705591) (lf 981883680853491758) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003056068993060733092) (lf 1135039055815180400) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162395) (lf 7010591498306157215776) (lf 3162395) (lf 3162395))) (node (node (lf 88859811120685952419553286) (lf 1144046255808168048) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399365) (lf 8043699249423435006004) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 1022424878559035428) (lf 8389533805) (lf 8389533805)) (node (lf 3490135) (lf 8191183127821809025072) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1646745) (lf 16107233392) (lf 1646745) (lf 1646745)) (node (lf 97318323159184) (lf 138552156323916) (lf 97318323159184) (lf 97318323159184)) (node (lf 62127843434513) (lf 102260353433658) (lf 62127843434513) (lf 62127843434513)) (node (lf 1859795) (lf 6789194529629104635916) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 1135006071204577332) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 9371756731943835041836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766861) (lf 125352379449428) (lf 139103053766861) (lf 139103053766861)) (node (lf 140204310257855) (lf 1153009475603660822) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14832328853) (lf 8926183508) (lf 14832328853) (lf 14832328853)) (node (lf 401441) (lf 102262634922030) (lf 401441) (lf 401441)) (node (lf 66527500755045) (lf 1022408384407977998) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359023) (lf 1153035864554209312) (lf 3359023) (lf 3359023))) (node (node (lf 7046832169) (lf 119858310889516) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 1026919677798563892) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 1044959919260631078) (lf 16980484301) (lf 16980484301)) (node (lf 3424613) (lf 140751985311792) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138823) (lf 3506547) (lf 140752253812792) (lf 1138823)) (node (lf 12550758563) (lf 100067638165556) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301387) (lf 1135006070466347060) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129454063665) (lf 140752723574840) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887652990688889487364) (lf 1035922481355735084) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 15435874390) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 8412643151291691417676) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 1153009475066789902) (lf 8121147495) (lf 8121147495))) (node (node (lf 810731505810817156) (lf 102263507550266) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124557991190806554) (lf 94563772039212) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139652943790286) (lf 1135039055815114838) (lf 139652943790286) (lf 139652943790286)) (node (lf 3514795) (lf 999917874599149590) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 139647037456470) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1144034160575987758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992018976014504) (lf 1022407285433204758) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3260741) (lf 140751985213476) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1155205) (lf 3506557) (lf 1044953873959944260) (lf 1155205)) (node (lf 130303739076749) (lf 12214501430) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 981884780365398070) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789224625) (lf 140752723689542) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 113259362508934) (lf 126452897726510) (lf 113259362508934) (lf 113259362508934)) (node (lf 828761849185206420) (lf 131956831289446) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 47834326425623) (lf 9371972922318135263308) (lf 47834326425623) (lf 47834326425623)) (node (lf 1024123) (lf 972891878251429902) (lf 1024123) (lf 1024123))) (node (node (lf 10268893333) (lf 112159112200268) (lf 10268893333) (lf 10268893333)) (node (lf 1024053) (lf 9371972904725949218860) (lf 1024053) (lf 1024053)) (node (lf 1876069) (lf 9371981942711529554020) (lf 1876069) (lf 1876069)) (node (lf 3260687) (lf 972868789714862112) (lf 3260687) (lf 3260687))) (node (node (lf 125906229502117) (lf 1144039658738401380) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035941177349128326) (lf 8855256909476329340980) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941675) (lf 1022421579755667488) (lf 1941675) (lf 1941675)) (node (lf 3244369) (lf 1153029267886997542) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1187975) (lf 13691314252) (lf 1153043564356943952) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 131953878499386) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609439695047) (lf 1135007169977974838) (lf 122609439695047) (lf 122609439695047)) (node (lf 111830139851395718072385586) (lf 7674485122781442850828) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940559) (lf 981883683873701940) (lf 14026940559) (lf 14026940559)) (node (lf 105015777091763) (lf 1144008871808188460) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765696388194831515674) (lf 9371981930616901648462) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089087) (lf 972867689397911572) (lf 2089087) (lf 2089087))) (node (node (lf 12550627475) (lf 1144026463994478599) (lf 12550627475) (lf 12550627475)) (node (lf 12819316918) (lf 918834384642424878) (lf 12819316918) (lf 12819316918)) (node (lf 57731273252903) (lf 1022405085738827788) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359011) (lf 8191183119025716002848) (lf 3359011) (lf 3359011))) (node (node (lf 1035920284480454790) (lf 139647037456504) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638077641) (lf 918833288083767348) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 124809335046180) (lf 7315693645) (lf 7315693645)) (node (lf 3473755) (lf 990896383437815856) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1006739467) (lf 16912449541) (lf 1006739467) (lf 1006739467)) (node (lf 131953274978448) (lf 125358150811726) (lf 131953274978448) (lf 131953274978448)) (node (lf 7583965201) (lf 1026922976333447226) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 8191147079233580695564) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 918834388602028086) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 8855256905078282829868) (lf 1515577) (lf 1515577)) (node (lf 138553297944780) (lf 1144040757645852756) (lf 138553297944780) (lf 138553297944780)) (node (lf 9445881521099733975230) (lf 972868789043773462) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14832377997) (lf 125353251864660) (lf 14832377997) (lf 14832377997)) (node (lf 97322144410151951708749891) (lf 1144026463994478638) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500754985) (lf 124809066430478) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309873) (lf 140752253616160) (lf 3309873) (lf 3309873))) (node (node (lf 12416524455) (lf 138550008840236) (lf 12416524455) (lf 12416524455)) (node (lf 14698504387) (lf 1144013269855027252) (lf 14698504387) (lf 14698504387)) (node (lf 8523751535) (lf 1022424879364341808) (lf 8523751535) (lf 8523751535)) (node (lf 3359079) (lf 7305766438277950718008) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 990899682509619256) (lf 155653)) (node (lf 12416589993) (lf 13690830894) (lf 12416589993) (lf 12416589993)) (node (lf 44535388921869) (lf 9298140896832749518900) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927727) (lf 1022421581366280248) (lf 7449927727) (lf 7449927727))) (node (node (lf 9597722763) (lf 17046757502) (lf 9597722763) (lf 9597722763)) (node (lf 3557187619) (lf 139651802185806) (lf 3557187619) (lf 3557187619)) (node (lf 132505178595529) (lf 8855419042361449857082) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389566565) (lf 1153030365653811212) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013756563) (lf 1035927976698888197) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 9371783753541599313964) (lf 8120639529) (lf 8120639529)) (node (lf 6376054863) (lf 1026940568519524438) (lf 6376054863) (lf 6376054863)) (node (lf 17249059068) (lf 990893083158052886) (lf 17249059068) (lf 17249059068))) (node (node (lf 120956615032972) (lf 9060679764) (lf 120956615032972) (lf 120956615032972)) (node (lf 14161600707) (lf 138546787287086) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642313) (lf 1022408384810631188) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473719) (lf 972874287541518372) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335435) (lf 3449251) (lf 1153030369009254462) (lf 1335435)) (node (lf 3288703013) (lf 12080300084) (lf 3288703013) (lf 3288703013)) (node (lf 130306155323589) (lf 8412553067204515938358) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312604388730732592) (lf 124809066823742) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13758472331) (lf 1144008872412823596) (lf 13758472331) (lf 13758472331)) (node (lf 3557187605) (lf 125358956118106) (lf 3557187605) (lf 3557187605)) (node (lf 6107586579) (lf 1026932871938080844) (lf 6107586579) (lf 6107586579)) (node (lf 8523800631) (lf 1153012773601722382) (lf 8523800631) (lf 8523800631))) (node (node (lf 819738705199775878) (lf 981886982408585274) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1126004372998078618) (lf 981879282807259180) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 193520355377184) (lf 8855464095949909688410) (lf 193520355377184) (lf 193520355377184)) (node (lf 3227913) (lf 7674566195271317061658) (lf 3227913) (lf 3227913))) (node (node (lf 55528894308389) (lf 1080983766262743130) (lf 55528894308389) (lf 55528894308389)) (node (lf 47834058006599) (lf 1080990361923141678) (lf 47834058006599) (lf 47834058006599)) (node (lf 909411) (lf 124809066496022) (lf 909411) (lf 909411)) (node (lf 3342663) (lf 990888686185218086) (lf 3342663) (lf 3342663)))) (node (node (node (lf 122887) (lf 3473791) (lf 140751985492038) (lf 122887)) (node (lf 1062944631225090188) (lf 131953610063926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232238784527) (lf 1144014369366655030) (lf 52232238784527) (lf 52232238784527)) (node (lf 9445818464107209818288) (lf 15235514584) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3288473615) (lf 139647037456430) (lf 3288473615) (lf 3288473615)) (node (lf 1098979476296204436) (lf 139654083887216) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12618104419007622332438) (lf 1080976068808933452) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089211) (lf 140751985033230) (lf 2089211) (lf 2089211))) (node (node (lf 12416393365) (lf 981896878013235276) (lf 12416393365) (lf 12416393365)) (node (lf 4228341815) (lf 9372080991117006307372) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280612) (lf 1144039658134372452) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293461) (lf 6789194540624220913696) (lf 3293461) (lf 3293461))) (node (node (lf 8412526040113757855876) (lf 1135033558256893957) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416069) (lf 837768492509249588) (lf 5436416069) (lf 5436416069)) (node (lf 1859755) (lf 124809335013408) (lf 1859755) (lf 1859755)) (node (lf 3473749) (lf 140751985229862) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1253509) (lf 1106006) (lf 1044957173837004894) (lf 1253509)) (node (lf 7583703087) (lf 13690896460) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297806) (lf 8412634134196832010298) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007219) (lf 6789122472035066576908) (lf 2007219) (lf 2007219))) (node (node (lf 14027071633) (lf 1035926877187244039) (lf 14027071633) (lf 14027071633)) (node (lf 101717107859607) (lf 810742496698466348) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 8053768276) (lf 122610245066907) (lf 122610245066907)) (node (lf 115457101795695841518534718) (lf 1153025968144105492) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 120409073868947) (lf 1026933973798649934) (lf 120409073868947) (lf 120409073868947)) (node (lf 516145) (lf 1144014369366392878) (lf 516145) (lf 516145)) (node (lf 9076870068535266394310) (lf 1022421578413490188) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162407) (lf 990896382364074016) (lf 3162407) (lf 3162407))) (node (node (lf 2751782949) (lf 98967589650476) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 8855364995867386429492) (lf 6107537483) (lf 6107537483)) (node (lf 16175177957) (lf 828753599156125734) (lf 16175177957) (lf 16175177957)) (node (lf 3408225) (lf 972891880533131312) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286731) (lf 3441009) (lf 8191291218610912624696) (lf 286731)) (node (lf 3154485291) (lf 14630469678) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 1026919679140855860) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194343) (lf 118759604641848) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403045515) (lf 810742499986800684) (lf 10403045515) (lf 10403045515)) (node (lf 3959840787) (lf 15435874388) (lf 3959840787) (lf 3959840787)) (node (lf 1080978823360118984) (lf 8855464078357723643962) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7852564533) (lf 140751985016844) (lf 7852564533) (lf 7852564533))) (node (node (lf 46732801122323) (lf 1135007170581987382) (lf 46732801122323) (lf 46732801122323)) (node (lf 833265998702641304) (lf 8412634126500250615852) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825364451415) (lf 1135026961187029078) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 990896381692985366) (lf 3162371) (lf 3162371))) (node (node (lf 270353) (lf 125353386082390) (lf 270353) (lf 270353)) (node (lf 55531042021443) (lf 131948912230446) (lf 55531042021443) (lf 55531042021443)) (node (lf 132506789404873) (lf 1022424877485293588) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244349) (lf 1153018272636338212) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1597603) (lf 3187075) (lf 999917877283504190) (lf 1597603)) (node (lf 90673421184014633310388236) (lf 131953475846196) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121509793800333) (lf 918834385179476022) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507191877809) (lf 124809066872900) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7527046280383705464964) (lf 102263507337262) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339638464533) (lf 138553095848026) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 8486484170782192386124) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783927) (lf 990888684574605326) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253401) (lf 102262634921989) (lf 1253401) (lf 1253401)) (node (lf 483381) (lf 1144008871808516140) (lf 483381) (lf 483381)) (node (lf 843875) (lf 9298194960918998990938) (lf 843875) (lf 843875)) (node (lf 3178765) (lf 140751985131546) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414891845003001860) (lf 1035953267681312868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 139646433427502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 1022424877887946778) (lf 811083) (lf 811083)) (node (lf 3457357) (lf 990893084231794726) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1171591) (lf 126452897726469) (lf 1153049061244076102) (lf 1171591)) (node (lf 34637904994343) (lf 112162668904506) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364581849158054887438) (lf 8486529194683838267446) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958547) (lf 17181638755) (lf 958547) (lf 958547))) (node (node (lf 5435957261) (lf 918833288956182580) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930791) (lf 810742494416715820) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564262040) (lf 9372081008709192351820) (lf 14564262040) (lf 14564262040)) (node (lf 1711436586065756268) (lf 1153049057485979662) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14564139161) (lf 1080976069681348684) (lf 14564139161) (lf 14564139161)) (node (lf 8523341879) (lf 927840484519739438) (lf 8523341879) (lf 8523341879)) (node (lf 9003074085041039229124) (lf 1135033558257041510) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227927) (lf 990888685782564896) (lf 3227927) (lf 3227927))) (node (node (lf 56628540203047) (lf 1144040757645852679) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 9371783757939645825076) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 1022408385884373028) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3408215) (lf 7674674293757002055728) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1384593) (lf 15301927012) (lf 140753059414120) (lf 1384593)) (node (lf 91882494582086001678942224) (lf 126457528238156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5436465229) (lf 9298077849736501100602) (lf 5436465229) (lf 5436465229)) (node (lf 2056419) (lf 972867688861040652) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 98964972961844) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 8855247897879028072492) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029609626) (lf 1135026961187029076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304358887615) (lf 140751985082388) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805797005) (lf 1135020364721520718) (lf 10805797005) (lf 10805797005)) (node (lf 4228259873) (lf 981886979388424238) (lf 4228259873) (lf 4228259873)) (node (lf 9076870067985174806694) (lf 1022439170599796748) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309863) (lf 972891879459389472) (lf 3309863) (lf 3309863))) (node (node (lf 3825541157) (lf 113261241024556) (lf 3825541157) (lf 3825541157)) (node (lf 13893214411) (lf 98964100251700) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 936839988602601510) (lf 16980484325) (lf 16980484325)) (node (lf 3514795) (lf 120960776011824) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 140751985377336) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 983086) (lf 11611234467) (lf 11611234467)) (node (lf 12249124496039062568972) (lf 9371981916323250487348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911055) (lf 120958628094008) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 94566926155820) (lf 13624369291) (lf 13624369291)) (node (lf 12148170899) (lf 17046683732) (lf 12148170899) (lf 12148170899)) (node (lf 1080978823360086160) (lf 9372026955618059157562) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16443547829) (lf 7674566188674247294990) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268876947) (lf 918836587625283642) (lf 10268876947) (lf 10268876947)) (node (lf 101716906541208) (lf 9371864818334892130348) (lf 101716906541208) (lf 101716906541208)) (node (lf 139652943790286) (lf 1144039658134208598) (lf 139652943790286) (lf 139652943790286)) (node (lf 3260675) (lf 1153030366324899862) (lf 3260675) (lf 3260675))) (node (node (lf 11208532131) (lf 9060679766) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 1026940568519524398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8855486620552901755048) (lf 1044959918052671508) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359043) (lf 8560226089090658467876) (lf 3359043) (lf 3359043)))) (node (node (node (lf 172037) (lf 3416479) (lf 972891881875308612) (lf 172037)) (node (lf 97318390243469) (lf 102266795671606) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 9371864823832450269238) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057660081) (lf 118760544165958) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9961593089371192508422) (lf 8926183470) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 99517816152213) (lf 15301804132) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308434414017740820) (lf 8486529206778466173004) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693419988264583224) (lf 7674701296663068655630) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 2214797333) (lf 1144016568860000314) (lf 2214797333) (lf 2214797333)) (node (lf 8389091381) (lf 9298140892434703007788) (lf 8389091381) (lf 8389091381)) (node (lf 1892579) (lf 8855473108646722584676) (lf 1892579) (lf 1892579)) (node (lf 3162383) (lf 1153011675298037792) (lf 3162383) (lf 3162383))) (node (node (lf 125905692565667) (lf 1135032459349426276) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 819754093999734836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958125) (lf 1022413883174158368) (lf 1958125) (lf 1958125)) (node (lf 3457359) (lf 990896382766727206) (lf 3457359) (lf 3457359)))) (node (node (node (lf 204807) (lf 12080701492) (lf 140751985573968) (lf 204807)) (node (lf 34637770711055) (lf 119859250413626) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945543) (lf 1035927977907241014) (lf 122609573945543) (lf 122609573945543)) (node (lf 974899) (lf 140754334498910) (lf 974899) (lf 974899))) (node (node (lf 9731956877) (lf 98965106884660) (lf 9731956877) (lf 9731956877)) (node (lf 65424633159703) (lf 1026915279751725100) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696389844703002698) (lf 8855464089352839921742) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1153060609606975708) (lf 8191075026037589147668) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 50031738707979) (lf 112159246712908) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216705583) (lf 1026919677798285358) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 1144052852273938552) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195163) (lf 7674674284960909033504) (lf 3195163) (lf 3195163))) (node (node (lf 127005875314855) (lf 138547391594616) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564270277) (lf 8412634130898297126964) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 936838889090973732) (lf 7584194637) (lf 7584194637)) (node (lf 3359067) (lf 8560118009296671146032) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1646761) (lf 983045) (lf 1646761) (lf 1646761)) (node (lf 131953275011240) (lf 139651667968076) (lf 131953275011240) (lf 131953275011240)) (node (lf 5436448841) (lf 1026922976333430842) (lf 5436448841) (lf 5436448841)) (node (lf 1859763) (lf 7010555458514021908492) (lf 1859763) (lf 1859763))) (node (node (lf 3422773267) (lf 1144013270325116980) (lf 3422773267) (lf 3422773267)) (node (lf 9076626847213796245654) (lf 7527091331768779194412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 1144039658134208596) (lf 14832853197) (lf 14832853197)) (node (lf 140203773386943) (lf 972867689532129302) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14832328845) (lf 9060401236) (lf 14832328845) (lf 14832328845)) (node (lf 3825606689) (lf 1144016568389681198) (lf 3825606689) (lf 3825606689)) (node (lf 57731273498665) (lf 1022413881966198798) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408175) (lf 120960775880736) (lf 3408175) (lf 3408175))) (node (node (lf 7046897705) (lf 125355869110316) (lf 7046897705) (lf 7046897705)) (node (lf 13893198019) (lf 1080962874132316212) (lf 13893198019) (lf 13893198019)) (node (lf 16980484269) (lf 140752723427366) (lf 16980484269) (lf 16980484269)) (node (lf 3457381) (lf 1044956071641022512) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1153043562746331192) (lf 1204359)) (node (lf 12550758539) (lf 102266661453876) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 1144013269855305780) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992464) (lf 140749837393976) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887797105876965343236) (lf 1080958477495304236) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550824099) (lf 16107044950) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 8486430127586663841868) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 972867688995258382) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 102260219002887) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 981879282807242796) (lf 105015911276715) (lf 105015911276715)) (node (lf 17047478478) (lf 1144046255204073558) (lf 17047478478) (lf 17047478478)) (node (lf 3547567) (lf 1044953870872936470) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 1026940570734198874) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 1035953265466703918) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909421) (lf 1022408384944848918) (lf 909421) (lf 909421)) (node (lf 3342661) (lf 999920074561929252) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1220741) (lf 3359103) (lf 140751985475652) (lf 1220741)) (node (lf 792728653582860428) (lf 12214517814) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 1026920777310191670) (lf 1695823) (lf 1695823)) (node (lf 141303419117745) (lf 124809066971216) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 113259295359110) (lf 131950321729582) (lf 113259295359110) (lf 113259295359110)) (node (lf 1098979476296319140) (lf 15436021862) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65427317907527) (lf 8855473095452583051340) (lf 65427317907527) (lf 65427317907527)) (node (lf 1040507) (lf 1153035863346249742) (lf 1040507) (lf 1040507))) (node (node (lf 10805780631) (lf 112155823800327) (lf 10805780631) (lf 10805780631)) (node (lf 1024045) (lf 9371981911925203976236) (lf 1024045) (lf 1024045)) (node (lf 59930430971973) (lf 1080989262948466788) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178773) (lf 990883188224344096) (lf 3178773) (lf 3178773))) (node (node (lf 6641602578041397330052) (lf 1080990361923141637) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 9297978767246163886132) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 1022424878290599968) (lf 1958115) (lf 1958115)) (node (lf 3260753) (lf 1153030367398641702) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1253511) (lf 13825531982) (lf 1153049061915164752) (lf 1253511)) (node (lf 1450033) (lf 12483231802) (lf 1450033) (lf 1450033)) (node (lf 122609439662223) (lf 1144014369366933558) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023669) (lf 972855594232954892) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 1026919680013271092) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 6862999537914772619308) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350227) (lf 9372026966613175435342) (lf 122610379350227) (lf 122610379350227)) (node (lf 14093884496544902529118) (lf 1153011674492731412) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14698111123) (lf 1144026464598868044) (lf 14698111123) (lf 14698111123)) (node (lf 139650796044470) (lf 100061195714606) (lf 139650796044470) (lf 139650796044470)) (node (lf 108203214782563847118798918) (lf 1022407284762116108) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195173) (lf 8560118000500578123808) (lf 3195173) (lf 3195173))) (node (node (lf 8486322021408760414342) (lf 1144052852743716988) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638143177) (lf 9371864822732938641460) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 1022439172210409508) (lf 7315693613) (lf 7315693613)) (node (lf 3490139) (lf 8191210149419573297200) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1812045835) (lf 16912523388) (lf 1812045835) (lf 1812045835)) (node (lf 1080961228892078224) (lf 126457662455886) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 101553901283135817486237712) (lf 1080966172667199546) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389599349) (lf 8560081960708442816524) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161191059) (lf 927841587856785462) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 9371765739143089799212) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 131949449314388) (lf 1826911) (lf 1826911)) (node (lf 9445881521099197104318) (lf 990883187553255446) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14832279693) (lf 126450682986501) (lf 14832279693) (lf 14832279693)) (node (lf 13356277955) (lf 1035941170838618158) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 124809334865934) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522869) (lf 1153043561135718432) (lf 3522869) (lf 3522869))) (node (node (lf 15637749927) (lf 139649520484396) (lf 15637749927) (lf 15637749927)) (node (lf 14698504331) (lf 8412697181293080428596) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 1022431476434206768) (lf 7584211023) (lf 7584211023)) (node (lf 3424615) (lf 7674701319752812838968) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 1153030368606601272) (lf 90119)) (node (lf 15637815465) (lf 13825065006) (lf 15637815465) (lf 15637815465)) (node (lf 59928820162629) (lf 9371927873127721943092) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735119) (lf 1022424879901212728) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403029131) (lf 94566925844524) (lf 10403029131) (lf 10403029131)) (node (lf 3959873587) (lf 704596) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595473) (lf 981886981401952314) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389566549) (lf 972891878117212172) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161240211) (lf 1035927978913873974) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 918828887621337132) (lf 8120639513) (lf 8120639513)) (node (lf 8523604055) (lf 1035947767908483158) (lf 8523604055) (lf 8523604055)) (node (lf 141304291885296) (lf 8191183113528157863958) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 120957017686156) (lf 138547525812308) (lf 120957017686156) (lf 120957017686156)) (node (lf 14161633475) (lf 139646433132590) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642281) (lf 1022413882368851988) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 990888686051000356) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3473785) (lf 972891881472655422) (lf 1597579)) (node (lf 26941055082509) (lf 119858847760436) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 8855274924974350483510) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192074417) (lf 1044959920871243838) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11611021453) (lf 98964972404782) (lf 11611021453) (lf 11611021453)) (node (lf 29140480991253) (lf 126458467762266) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 1080976068271833164) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 6789194530728616263694) (lf 7986798679) (lf 7986798679))) (node (node (lf 83573018345606) (lf 1026922978548154426) (lf 83573018345606) (lf 83573018345606)) (node (lf 1126004372998013082) (lf 1026915279752052780) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 23622975520) (lf 1026940569861783642) (lf 23622975520) (lf 23622975520)) (node (lf 3260681) (lf 8191075029336124031002) (lf 3260681) (lf 3260681))) (node (node (lf 55528894341157) (lf 119855828107354) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 126451891093550) (lf 56630151028807) (lf 56630151028807)) (node (lf 1007727) (lf 124809334931478) (lf 1007727) (lf 1007727)) (node (lf 3375437) (lf 8191147093527231856678) (lf 3375437) (lf 3375437)))) (node (node (node (lf 188423) (lf 3506559) (lf 999920076843630662) (lf 188423)) (node (lf 1062946280693858444) (lf 12214796342) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 43435743043599) (lf 8412697182392592056374) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445818464106941382832) (lf 122060287008862) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5435957263) (lf 819754097153851444) (lf 5435957263) (lf 5435957263)) (node (lf 1499191) (lf 16912449656) (lf 1499191) (lf 1499191)) (node (lf 1777864) (lf 9372026965513663807564) (lf 1777864) (lf 1777864)) (node (lf 2056411) (lf 999920073085534222) (lf 2056411) (lf 2056411))) (node (node (lf 14563877013) (lf 1026932871938015237) (lf 14563877013) (lf 14563877013)) (node (lf 4228341807) (lf 819754091852234798) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076771388835266596) (lf 9372081021903331885156) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326229) (lf 7010555469509138186272) (lf 3326229) (lf 3326229))) (node (node (lf 1368103) (lf 1135033558995271782) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 8043618184630142189620) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 1022439171941974048) (lf 2056395) (lf 2056395)) (node (lf 3490133) (lf 140752253665318) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1384581) (lf 14630821978) (lf 140752388292702) (lf 1384581)) (node (lf 62125695688721) (lf 13690912844) (lf 62125695688721) (lf 62125695688721)) (node (lf 8781650092566125265038) (lf 8486421110491804434490) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023651) (lf 7674566187574735667212) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 1035926879402246196) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669463) (lf 8043591158634331406380) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 139646433149012) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304358953183) (lf 972886381095862292) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 120409073868939) (lf 1035941170838618117) (lf 120409073868939) (lf 120409073868939)) (node (lf 516129) (lf 918836583665713198) (lf 516129) (lf 516129)) (node (lf 9076870068535266394278) (lf 1022424876948422668) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211559) (lf 1153025968949411872) (lf 3211559) (lf 3211559))) (node (node (lf 3288670247) (lf 100067101294636) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 9371873829932193398836) (lf 6107553867) (lf 6107553867)) (node (lf 16980517101) (lf 1022421580158320678) (lf 16980517101) (lf 16980517101)) (node (lf 3440993) (lf 8191291214212866113584) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548875) (lf 3457393) (lf 1153035866164822072) (lf 548875)) (node (lf 3154468899) (lf 15301640238) (lf 3154468899) (lf 3154468899)) (node (lf 12249124497688531386436) (lf 9371972909123995729972) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114734831) (lf 124809066774584) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476787339) (lf 819749699107340332) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 16107044948) (lf 12282405043) (lf 12282405043)) (node (lf 941365585509941392) (lf 1026922977675739194) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852433461) (lf 6124994650483552600078) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801155093) (lf 1135007170716205110) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717040857256) (lf 8486421102795223040044) (lf 101717040857256) (lf 101717040857256)) (node (lf 69825364451407) (lf 1144034160575987798) (lf 69825364451407) (lf 69825364451407)) (node (lf 3187075) (lf 1153025968278323222) (lf 3187075) (lf 3187075))) (node (node (lf 10805772432) (lf 126452763508822) (lf 10805772432) (lf 10805772432)) (node (lf 55531042054213) (lf 8053768238) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789404841) (lf 936830092997951508) (lf 132506789404841) (lf 132506789404841)) (node (lf 3350935) (lf 1153022670682914852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 1044953873557291070) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 12080578612) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629901) (lf 8043699250522946633782) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057856721) (lf 124809335308356) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1171471) (lf 102263641554990) (lf 1171471) (lf 1171471)) (node (lf 3557072917) (lf 139652607492186) (lf 3557072917) (lf 3557072917)) (node (lf 1531287650685304900) (lf 8855419052257054507084) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16577781943) (lf 1153018271159943182) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910037) (lf 102263507845178) (lf 1677910037) (lf 1677910037)) (node (lf 483373) (lf 8412697176895033917484) (lf 483373) (lf 483373)) (node (lf 811075) (lf 9371981937213971415130) (lf 811075) (lf 811075)) (node (lf 3195149) (lf 7674584212968361459744) (lf 3195149) (lf 3195149))) (node (node (lf 95119098552483) (lf 1080989263820882020) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821735768226848774) (lf 1144052852273938478) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811051) (lf 124809066528794) (lf 811051) (lf 811051)) (node (lf 3490125) (lf 8191183122324250886182) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1237127) (lf 11543830572) (lf 120960776274000) (lf 1237127)) (node (lf 26941189316623) (lf 113262180548666) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 8855464076158700388406) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958515) (lf 17181728984) (lf 958515) (lf 958515))) (node (node (lf 3288604689) (lf 927840488210939956) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930775) (lf 918828887084220460) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564262040) (lf 113255469711438) (lf 14564262040) (lf 14564262040)) (node (lf 141304224719069) (lf 972859992816402452) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7969822190145161576596) (lf 1080976069815566412) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341871) (lf 98961684070446) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229092) (lf 1144040757646000230) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277079) (lf 8191147090228696973344) (lf 3277079) (lf 3277079))) (node (node (lf 88858040197222780681601030) (lf 1144040758250029158) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 7600977391653600460852) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 1022413883442593828) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 972878686393401392) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646737) (lf 15436144742) (lf 1153049062854688862) (lf 1646737)) (node (lf 132503030833321) (lf 131955086458956) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843434573) (lf 9371864826031473524794) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056403) (lf 8191093036038052151308) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 98964099989511) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 810742498980167724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 1144034160575987796) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304358756543) (lf 972865490508840982) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14832378011) (lf 1135020364855738446) (lf 14832378011) (lf 14832378011)) (node (lf 466993) (lf 1026922976333217838) (lf 466993) (lf 466993)) (node (lf 1908841) (lf 1044959917515800588) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 8191291205416773091360) (lf 3457325) (lf 3457325))) (node (node (lf 7046766629) (lf 11543412780) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 1144013269855010868) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 1022431475763118118) (lf 15906676941) (lf 15906676941)) (node (lf 3375461) (lf 999917876343980080) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 999920075904106552) (lf 1138821)) (node (lf 12550774955) (lf 16912449582) (lf 12550774955) (lf 12550774955)) (node (lf 12249124497688531337228) (lf 1080962874669400116) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718415) (lf 1044959920468590648) (lf 17114718415) (lf 17114718415))) (node (node (lf 7453250302387237781643) (lf 1026915281966759980) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550856883) (lf 14630469718) (lf 12550856883) (lf 12550856883)) (node (lf 1080978823225868432) (lf 9372080998813587701818) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023543) (lf 972865489971970062) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 927843786880041018) (lf 12147925139) (lf 12147925139)) (node (lf 1531963) (lf 927836087010312236) (lf 1531963) (lf 1531963)) (node (lf 14967062734) (lf 126451891093590) (lf 14967062734) (lf 14967062734)) (node (lf 3416479) (lf 1153035863883120662) (lf 3416479) (lf 3416479))) (node (node (lf 11476967587) (lf 138547391594582) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 1080983764853276718) (lf 125907840311491) (lf 125907840311491)) (node (lf 1049465172316979368) (lf 1022401787874983958) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3195205) (lf 1153035864822644772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 303109) (lf 3441021) (lf 990906280384790596) (lf 303109)) (node (lf 130304007577765) (lf 112162400469046) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 981884780365381686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 141303419314385) (lf 124809066889286) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 79174434898054) (lf 119855693643822) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973625493) (lf 138553766936676) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 8855464088253328293964) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693419988264484920) (lf 990896381156114446) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 3825410069) (lf 927853682484691020) (lf 3825410069) (lf 3825410069)) (node (lf 8389091373) (lf 9371927868729675431980) (lf 8389091373) (lf 8389091373)) (node (lf 1859779) (lf 1035953266674679908) (lf 1859779) (lf 1859779)) (node (lf 3211535) (lf 6789149504627947126816) (lf 3211535) (lf 3211535))) (node (node (lf 125906229436579) (lf 1135032459483644004) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035937878814244998) (lf 8043600170231632674868) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941731) (lf 828750299010629664) (lf 1941731) (lf 1941731)) (node (lf 3178833) (lf 8191210143922015158310) (lf 3178833) (lf 3178833)))) (node (node (node (lf 204817) (lf 12214919222) (lf 999920077514719312) (lf 204817)) (node (lf 91277957943850287122169894) (lf 125356808634426) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 9371981917422762115126) (lf 114912858267791) (lf 114912858267791)) (node (lf 811091) (lf 140753059471464) (lf 811091) (lf 811091))) (node (node (lf 10805715087) (lf 98964972683316) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407855654) (lf 94566053429292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696389844703002650) (lf 9298185947122674466894) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1153060609606910172) (lf 1153009475469443092) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1270046982567772170) (lf 1144026463994478597) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 69823216672815) (lf 1144013269854748718) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 1022398488668962828) (lf 1892455) (lf 1892455)) (node (lf 3244315) (lf 972878685319659552) (lf 3244315) (lf 3244315))) (node (node (lf 127005875298467) (lf 138547525812344) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012101) (lf 8486421107193269551156) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 1022431475628900388) (lf 7584194605) (lf 7584194605)) (node (lf 3391835) (lf 1153022671488221232) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7379454317793767374980) (lf 983047) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1080961228892078224) (lf 13825114190) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 7583965261) (lf 102262635135034) (lf 7583965261) (lf 7583965261)) (node (lf 1728691) (lf 972874285930905612) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 1144013270459334708) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 8043600165833586163756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353243) (lf 1080990361923141716) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099734106334) (lf 6789149499130388987926) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10805747853) (lf 119855827861588) (lf 10805747853) (lf 10805747853)) (node (lf 1441185969377509408) (lf 981896874993221678) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 66528037642343) (lf 1022424877082640398) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440943) (lf 999917875270238240) (lf 3440943) (lf 3440943))) (node (node (lf 11342766245) (lf 131952938975276) (lf 11342766245) (lf 11342766245)) (node (lf 14698537163) (lf 98964100268084) (lf 14698537163) (lf 14698537163)) (node (lf 15906480301) (lf 1022418282294476848) (lf 15906480301) (lf 15906480301)) (node (lf 3506533) (lf 140752253747248) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 990899682912272446) (lf 1335431)) (node (lf 837764100167843978) (lf 112162266251316) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121509793849541) (lf 9372080995515052818484) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577312605488510992432) (lf 1022424880303865918) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81000834017446539126980612) (lf 94566926450732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 983126) (lf 12550824083) (lf 12550824083)) (node (lf 5704933395) (lf 927853681478058060) (lf 5704933395) (lf 5704933395)) (node (lf 8121147447) (lf 7674593210272011567118) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632912558071889926) (lf 102263507566650) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015911276699) (lf 1080958476085788716) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376005665) (lf 139646433427542) (lf 6376005665) (lf 6376005665)) (node (lf 3383707) (lf 140751985098774) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 1026940570868416602) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 1080989262411497518) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893027) (lf 1022413882503069718) (lf 893027) (lf 893027)) (node (lf 3211591) (lf 140752253648932) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1351813) (lf 3383707) (lf 1153035867104346182) (lf 1351813)) (node (lf 1062946280693907620) (lf 119858981978166) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535523139599) (lf 1035927976699150390) (lf 44535523139599) (lf 44535523139599)) (node (lf 9445818464107210014928) (lf 124809335406672) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1187857) (lf 8926461998) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319124) (lf 138553901154406) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232641372183) (lf 1035940072535146572) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007707) (lf 120960775733262) (lf 1007707) (lf 1007707))) (node (node (lf 12416393367) (lf 112159246417996) (lf 12416393367) (lf 12416393367)) (node (lf 8389042221) (lf 9298239971626505338924) (lf 8389042221) (lf 8389042221)) (node (lf 59930430971941) (lf 9298240002412830916708) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195157) (lf 8191102054232423186464) (lf 3195157) (lf 3195157))) (node (node (lf 8412490009117514285188) (lf 1080990363466727526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 9371765743541136310324) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 1022425977802244128) (lf 1958091) (lf 1958091)) (node (lf 3375445) (lf 8560226090190170095654) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1384583) (lf 688133) (lf 122060556402782) (lf 1384583)) (node (lf 3288719405) (lf 138550948364346) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297862) (lf 9372080996614564446262) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056437) (lf 7231790286609372577804) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 1026919677798285319) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 7527082324569524437036) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350219) (lf 1144027563506466894) (lf 122610379350219) (lf 122610379350219)) (node (lf 14093884496544902529086) (lf 972868788909555732) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12550627467) (lf 113258758045774) (lf 12550627467) (lf 12550627467)) (node (lf 17047216314) (lf 981884780365135918) (lf 17047216314) (lf 17047216314)) (node (lf 108203214782563847118798886) (lf 1022408384273760268) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227941) (lf 1153022670414479392) (lf 3227941) (lf 3227941))) (node (node (lf 1035927981128999046) (lf 1144052852273938439) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443769540) (lf 927840485056823348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501005) (lf 1044959919126413348) (lf 8389501005) (lf 8389501005)) (node (lf 3539291) (lf 1153025970023153712) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1812062219) (lf 16912449543) (lf 1812062219) (lf 1812062219)) (node (lf 1466419) (lf 131955220676686) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 102262635151418) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121131109) (lf 1153018271025725452) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403111059) (lf 100064618512438) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136309) (lf 8412553061706957799468) (lf 66524279136309) (lf 66524279136309)) (node (lf 6376087639) (lf 1144046255204073556) (lf 6376087639) (lf 6376087639)) (node (lf 9408965512754617893054) (lf 1153012774138593302) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 87971266199692) (lf 126452897726548) (lf 87971266199692) (lf 87971266199692)) (node (lf 13624713411) (lf 113257751363630) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 1022399588717477908) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359031) (lf 1153049058693939232) (lf 3359031) (lf 3359031))) (node (node (lf 11879653541) (lf 12080021550) (lf 11879653541) (lf 11879653541)) (node (lf 8043708269824413548682) (lf 8486484157588052852788) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 124809066709040) (lf 7584210991) (lf 7584210991)) (node (lf 3457383) (lf 972881985465204792) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155655) (lf 3375473) (lf 972891881070002232) (lf 155655)) (node (lf 15637881001) (lf 688174) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 8486529193584326639668) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 936849884207251512) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476770955) (lf 94567060062252) (lf 11476770955) (lf 11476770955)) (node (lf 3691405347) (lf 14630469716) (lf 3691405347) (lf 3691405347)) (node (lf 132505178579145) (lf 9371927876426256826426) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389566517) (lf 1153035863212032012) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 1080963975053443126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974313) (lf 918828887755554860) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523604047) (lf 1080983764853276758) (lf 8523604047) (lf 8523604047)) (node (lf 17249059056) (lf 1153022669743390742) (lf 17249059056) (lf 17249059056))) (node (node (lf 1318945) (lf 139647037456468) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 119852807929902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404901) (lf 1022418280415428628) (lf 132506789404901) (lf 132506789404901)) (node (lf 3440955) (lf 8191147092427720228900) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3506553) (lf 1153035866567475262) (lf 1335443)) (node (lf 3288702989) (lf 125356405981236) (lf 3288702989) (lf 3288702989)) (node (lf 121510062301325) (lf 837769594302578742) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303419363537) (lf 1022425980218163268) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 13758505101) (lf 100064484048942) (lf 13758505101) (lf 13758505101)) (node (lf 3825639461) (lf 131956025983066) (lf 3825639461) (lf 3825639461)) (node (lf 14698569875) (lf 112158239785036) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 7010555459613533536270) (lf 7986798647) (lf 7986798647))) (node (node (lf 100065759912070) (lf 1026922978682372154) (lf 100065759912070) (lf 100065759912070)) (node (lf 1126002723126591642) (lf 1080958476085805100) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1859683) (lf 9298185953719744233562) (lf 1859683) (lf 1859683)) (node (lf 3293449) (lf 972891879056736282) (lf 3293449) (lf 3293449))) (node (node (lf 88253503491431971867082756) (lf 1144034161180262490) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 1135039055815114798) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 1044959918186889238) (lf 909387) (lf 909387)) (node (lf 3391821) (lf 7305739406784581795878) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 98964972404743) (lf 140752253927494) (lf 319495)) (node (lf 26941189349415) (lf 138550679928886) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104501263) (lf 8855419040162426601526) (lf 52232104501263) (lf 52232104501263)) (node (lf 9445818463007429755056) (lf 124809469689950) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2214731789) (lf 819754097288069172) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930803) (lf 17046683768) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564262040) (lf 1135019264605880396) (lf 14564262040) (lf 14564262040)) (node (lf 2056379) (lf 140752253468686) (lf 2056379) (lf 2056379))) (node (node (lf 12416458905) (lf 1026932871938015239) (lf 12416458905) (lf 12416458905)) (node (lf 8523341883) (lf 837768490630152238) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644005) (lf 9298240003512342544486) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162391) (lf 7674638256163890004000) (lf 3162391) (lf 3162391))) (node (node (lf 30239724199971) (lf 1144040757645852677) (lf 30239724199971) (lf 30239724199971)) (node (lf 7047094345) (lf 8412553066105004310580) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 1044959918857977888) (lf 2056363) (lf 2056363)) (node (lf 3539285) (lf 7010591507102250238000) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1646725) (lf 14630838362) (lf 140753059381352) (lf 1646725)) (node (lf 7583703085) (lf 119860458373196) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092016033906830) (lf 8855355991966666555450) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023635) (lf 1153009474932572172) (lf 2023635) (lf 2023635))) (node (node (lf 7674638256168252850316) (lf 1080962875541815348) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642841239) (lf 8412526040109193527340) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029675210) (lf 1026940568519524436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304358953151) (lf 999917874464931860) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 981886983751221386) (lf 1035941173053407310) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228325425) (lf 102260219002926) (lf 4228325425) (lf 4228325425)) (node (lf 8781695141208057757862) (lf 1022431474018287628) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227943) (lf 1153029267484344352) (lf 3227943) (lf 3227943))) (node (node (lf 3825541159) (lf 102266124582956) (lf 3825541159) (lf 3825541159)) (node (lf 6107521091) (lf 981883680853753908) (lf 6107521091) (lf 6107521091)) (node (lf 16175177933) (lf 1022424878693253158) (lf 16175177933) (lf 16175177933)) (node (lf 3473761) (lf 8560226095687728234544) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 120960776077368) (lf 286739)) (node (lf 3959808043) (lf 15435874350) (lf 3959808043) (lf 3959808043)) (node (lf 12248998395249496195084) (lf 8855473082258443518004) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175194319) (lf 118759604838456) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 837764097616855084) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 983124) (lf 12550840499) (lf 12550840499)) (node (lf 8855378520966094717072) (lf 9371972912422530613306) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980549861) (lf 6125039686479826386958) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182836929063844724740) (lf 1144014369836744758) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717040857240) (lf 8855355984270085161004) (lf 101717040857240) (lf 101717040857240)) (node (lf 69825364418639) (lf 1035953265466703958) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195139) (lf 1153029266813255702) (lf 3195139) (lf 3195139))) (node (node (lf 2617548835) (lf 126452897726550) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 138546787303470) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080992019110461640) (lf 1022431474555158548) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522881) (lf 1153025969217847332) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 3375485) (lf 140751985426494) (lf 1089541)) (node (lf 97318390292621) (lf 138550545711156) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 8412634131997808754742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303419347153) (lf 1044959921273897028) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 43433863553039) (lf 113258757996590) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568007182266614972436) (lf 126459138850916) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1531270608053633044) (lf 981896877006602316) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1693419988264583272) (lf 7010591488410552565774) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214797335) (lf 102262634921991) (lf 2214797335) (lf 2214797335)) (node (lf 1024059) (lf 8855419034664868462636) (lf 1024059) (lf 1024059)) (node (lf 811043) (lf 9372026973210245202010) (lf 811043) (lf 811043)) (node (lf 3244301) (lf 972867690203217952) (lf 3244301) (lf 3244301))) (node (node (lf 99517145063587) (lf 1080989262411497479) (lf 99517145063587) (lf 99517145063587)) (node (lf 127007486173379) (lf 6863008549512073887796) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 1022407286104293408) (lf 614443) (lf 614443)) (node (lf 3539277) (lf 1153022670817132582) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1368199) (lf 1105966) (lf 999917878491463760) (lf 1368199)) (node (lf 34637904994319) (lf 12482936890) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300615) (lf 1026920778652483638) (lf 114912858300615) (lf 114912858300615)) (node (lf 974947) (lf 1044959923018727518) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 927840488345157684) (lf 5436088337) (lf 5436088337)) (node (lf 31339772698647) (lf 94563771727916) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564262040) (lf 8412697195586731589710) (lf 14564262040) (lf 14564262040)) (node (lf 9445872513900345131228) (lf 7674566191972782178324) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269787) (lf 112158239719429) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 98961818288174) (lf 34638576148527) (lf 34638576148527)) (node (lf 8707908163813707907236) (lf 9372081023002843512934) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326231) (lf 1153018272367902752) (lf 3326231) (lf 3326231))) (node (node (lf 88859811120682653817520134) (lf 1135039056419192944) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012103) (lf 918833285667848244) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 1022418281489170468) (lf 7584194661) (lf 7584194661)) (node (lf 3473751) (lf 990893084902883376) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1384601) (lf 16107217008) (lf 1384601) (lf 1384601)) (node (lf 132503030833297) (lf 13691191372) (lf 132503030833297) (lf 132503030833297)) (node (lf 7583965263) (lf 9298086856935755857978) (lf 7583965263) (lf 7583965263)) (node (lf 2056371) (lf 1153012773467504652) (lf 2056371) (lf 2056371))) (node (node (lf 3422724115) (lf 1135006071070359604) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 9297969755648862617644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1035953265466703956) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204310388927) (lf 990879889018322966) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10403094669) (lf 1144027564110495822) (lf 10403094669) (lf 10403094669)) (node (lf 466977) (lf 1080966172666970158) (lf 466977) (lf 466977)) (node (lf 62129454243941) (lf 1022405085873045518) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522861) (lf 8560226086891635212320) (lf 3522861) (lf 3522861))) (node (node (lf 3825606697) (lf 11543429164) (lf 3825606697) (lf 3825606697)) (node (lf 14698520779) (lf 981883680853770292) (lf 14698520779) (lf 14698520779)) (node (lf 15906676909) (lf 124809066627110) (lf 15906676909) (lf 15906676909)) (node (lf 3391845) (lf 1044953872617766960) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1044956072177893432) (lf 1335429)) (node (lf 11611234443) (lf 17046683694) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082885) (lf 9372026952319524274228) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 140749837197368) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 1035922479140667397) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 15301640278) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 8043708269816829296716) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 990879888481452046) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147957909) (lf 102260219002885) (lf 12147957909) (lf 12147957909)) (node (lf 4228341787) (lf 8043708252224643252268) (lf 4228341787) (lf 4228341787)) (node (lf 17047478490) (lf 1144040757645852758) (lf 17047478490) (lf 17047478490)) (node (lf 3482023) (lf 120960775798806) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 138547525812310) (lf 12013838499) (lf 12013838499)) (node (lf 918844288368394372) (lf 1135026961187029038) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080992019110232232) (lf 1022405086409916438) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3227973) (lf 999917875538673700) (lf 3227973) (lf 3227973)))) (node (node (node (lf 565253) (lf 3473789) (lf 999917877686157380) (lf 565253)) (node (lf 130304007577741) (lf 113261912113206) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 1026920777310175286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419314353) (lf 1044959921408114758) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 927820697673220230) (lf 126450682675205) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702591025301) (lf 139653278580836) (lf 134702591025301) (lf 134702591025301)) (node (lf 1531287650685190164) (lf 1026932873280389196) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1693419988130267192) (lf 1153030365788028942) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 3825475609) (lf 112155823800325) (lf 3825475609) (lf 3825475609)) (node (lf 434221) (lf 8486529189186280128556) (lf 434221) (lf 434221)) (node (lf 1859747) (lf 9298194966416557129828) (lf 1859747) (lf 1859747)) (node (lf 3244303) (lf 7674593220167616217120) (lf 3244303) (lf 3244303))) (node (node (lf 99517413531813) (lf 1144039658604183652) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035941177416278150) (lf 8412535051706494795828) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941707) (lf 1022418281220735008) (lf 1941707) (lf 1941707)) (node (lf 3211601) (lf 1153025969352065062) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605869320014184452) (lf 12483354682) (lf 8560289163674697580624) (lf 79791760605869320014184452)) (node (lf 91277957880799342247591950) (lf 126456320278586) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 122609573945487) (lf 9372026953419035902006) (lf 122609573945487) (lf 122609573945487)) (node (lf 679987) (lf 5903597691702104670220) (lf 679987) (lf 679987))) (node (node (lf 11879456911) (lf 981883683739484212) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 1135001672419229740) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696389844702937114) (lf 9298194954321929224270) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1139548161054703836) (lf 7231862348601457147924) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1270064574753816586) (lf 1144026464464650316) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 140200551866551) (lf 837769590141796398) (lf 140200551866551) (lf 140200551866551)) (node (lf 65427989127239) (lf 1022399588180606988) (lf 65427989127239) (lf 65427989127239)) (node (lf 3277083) (lf 990893083829141536) (lf 3277083) (lf 3277083))) (node (node (lf 819747502366670982) (lf 139646903238776) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14564335817) (lf 8855355988668131672116) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 124809066610724) (lf 8389501029) (lf 8389501029)) (node (lf 3440987) (lf 972881984928333872) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138699) (lf 1106040) (lf 1138699) (lf 1138699)) (node (lf 131953275011216) (lf 119860592590926) (lf 131953275011216) (lf 131953275011216)) (node (lf 7583965257) (lf 1144016568389894202) (lf 7583965257) (lf 7583965257)) (node (lf 9224480056518695862450) (lf 990888684440387596) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 837769595174993974) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 8412535047308448284716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353229) (lf 126451891093588) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099734106302) (lf 7674593214670058078230) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14832378005) (lf 125351037140997) (lf 14832378005) (lf 14832378005)) (node (lf 4765294659) (lf 1026932871938015278) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755017) (lf 936826794463068174) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457327) (lf 140751985180704) (lf 3457327) (lf 3457327))) (node (node (lf 11879653543) (lf 11543707692) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 1135006070466068532) (lf 13893197963) (lf 13893197963)) (node (lf 7584211047) (lf 1022421580829409328) (lf 7584211047) (lf 7584211047)) (node (lf 3539301) (lf 1153043562209460272) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1153029269497610302) (lf 1597575)) (node (lf 1417261) (lf 113261777895476) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 7527109351664846848054) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510795824) (lf 936853182742134846) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887797121270329483268) (lf 1135001673023848492) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1482805) (lf 16912449622) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 9298086866831360507980) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 972868788506902542) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777027746147745798) (lf 102263641784378) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015911211163) (lf 94566053740588) (lf 105015911211163) (lf 105015911211163)) (node (lf 23623090256) (lf 1144052852273938518) (lf 23623090256) (lf 23623090256)) (node (lf 3178761) (lf 140752253534230) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 1035947767908483077) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 125352379449390) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 893003) (lf 1022424877619511318) (lf 893003) (lf 893003)) (node (lf 3227975) (lf 1153049058962374692) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1613957) (lf 3408255) (lf 120960776192070) (lf 1613957)) (node (lf 8707655931444491223180) (lf 125356540198966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784583) (lf 1080963973643943990) (lf 52232238784583) (lf 52232238784583)) (node (lf 9445818464107210014896) (lf 1044959922079203408) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1140973581) (lf 138547391594542) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 16107110512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672326) (lf 9298194953222417596492) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007675) (lf 999917874062278670) (lf 1007675) (lf 1007675))) (node (node (lf 14563877015) (lf 112159112216652) (lf 14563877015) (lf 14563877015)) (node (lf 1423205655862738988) (lf 9372026947921477763116) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 57731139018789) (lf 9372026978707803340900) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227925) (lf 8560036935707285307424) (lf 3227925) (lf 3227925))) (node (node (lf 8412526037914533249156) (lf 126451891093509) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 7527109350565335220276) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 1022431475360464928) (lf 1958059) (lf 1958059)) (node (lf 3391829) (lf 1153035864956862502) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1646727) (lf 688135) (lf 127558114541672) (lf 1646727)) (node (lf 62125695688749) (lf 139650460008506) (lf 62125695688749) (lf 62125695688749)) (node (lf 8191291231262545068174) (lf 918836584202731578) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007267) (lf 990873291277369356) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 1026919680147488820) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 7600869300864496861228) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350171) (lf 119852807929940) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884496544902398014) (lf 972878684514353172) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14698111115) (lf 113258758062158) (lf 14698111115) (lf 14698111115)) (node (lf 17047216310) (lf 1035927976698888238) (lf 17047216310) (lf 17047216310)) (node (lf 135805324288167) (lf 1022413881831981068) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260709) (lf 7674701306558673305632) (lf 3260709) (lf 3260709))) (node (node (lf 1035927981061849222) (lf 1144052852877934716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 8043708256622689763380) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 1022413883576811558) (lf 8389500973) (lf 8389500973)) (node (lf 3318163) (lf 990899681972748336) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885804043) (lf 16912539772) (lf 2885804043) (lf 2885804043)) (node (lf 3691421747) (lf 13825409102) (lf 3691421747) (lf 3691421747)) (node (lf 132505178595533) (lf 1144016568389910586) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121131093) (lf 1153022669072302092) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013723795) (lf 981884783385329718) (lf 12013723795) (lf 12013723795)) (node (lf 8120639543) (lf 837764096744439852) (lf 8120639543) (lf 8120639543)) (node (lf 6376087631) (lf 139646433427540) (lf 6376087631) (lf 6376087631)) (node (lf 141304359002353) (lf 8191147084731138834454) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 120957017735316) (lf 131950321729620) (lf 120957017735316) (lf 120957017735316)) (node (lf 14161584323) (lf 1135020364117164078) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 1022405086275698708) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408183) (lf 1153012775078117412) (lf 3408183) (lf 3408183))) (node (node (lf 12416524453) (lf 12214255662) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 8855419039062914973748) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 1044959919931719728) (lf 8523735143) (lf 8523735143)) (node (lf 3359083) (lf 990896383974686776) (lf 3359083) (lf 3359083)))))))
set_option maxRecDepth 524288 in
private def p29485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9028efc60f23bb0fac23151db80ba00740df51d9809a013c17b51d78c1e11fc32151d5a0f61fb28e9c52b0c061a9c0e5855c8edb203c3b651d187ca41f28e7c2f9057147363a88154a397071412d8254a393182c31f51c786ae46c28e2c49f0a1613523d9c80f0f65470e28586daa3831e0c8dd51bf807200f48da51bd807600f484c51bb84fe0bec16a51b98b7e190a40bc823092e205a3b8c83d0ee146de0f18df0a34f015c8d3809ea36b085412151b380c2019413851b18c1a1bda8d7c60b0ac91f4e3e9883d0fc2147a873d0e708191fce40787f28e1b010c38651ad8bfe156a391c81b0e46015a8c5d18b00ad463602b918d034d46ae3f88823106946a609e80748e8f20ac3a3519b828e466a40ac833102a1962392c72500ad1cf6416873ca34f1cb439051a5827e048a8d1c3b508cd1e064118780a34313e40c2519f9046205e40b86588e6720ac39950f58d4a12fc87a855aa33b1edc396c82d0e59466e0708074a3330cd41998888a32f038c03a5195808a1d2408f5193871212b28c8c99d133601d28c7c057035246363ad87208e4b1c9408888050e81462e391881b0f7146261378074a30f080c138475d90361d728c2c9b7137201d28c1c6c30d8e0d728c0c0d900e945fe0a58074a2fb04c426046cba0fa1a142cf86caa2f70bdc17780fd027a04928b4c6c509d613a42de9168a2bb457427685cb094e129410b9179842600b28bbc0e3031a01c42495175853a0a6c88e51738d861aa430886f6a2e31afc1a887e8a2df03840c65149a2921bda3e6c8230f991e263c887888f071e0c3fec80f0ff945b62629064a2d71f8c29051698cce1bf28b3c49f09fa134a8b2c0e5092a01cc13d51638d8e1b443318320a2c3443c2e5515f8d3e17fc36d515d8b8219c4276515b874e156a8acc56f0c3916462c8915784060c4a8aac47f08c1454e1f5842ea2a30f5403a43278d8e41dc193907905360a74890514f8bca1c1a3a8c82b0ea1436686c8056a0ef1b1c2e48219043641da8a6c49f098115862b08594a297179c31e51498cd20c82401c5f90db516c640185b0a263183437a511f87ea44c2418c6c70cea0a6c14e911f09dd1c5638a8830a28f11b430f483b8d7a0f8c2ee883aa28b17d48a05143842a45060548240a27f20f43e946e18d761b8289ec6c704360594193513b8c0a1b8284ac6c72129426e30686fa8f63426c3d851398c1e43023f4c6a30dbd1c6638c87e8a26f03f4094513586de3dea264c4f7086913162628071099144ce363832684ef0814138427384ee01ac139471d8fa61c74403861e8dbb181c35d86a306aa1b72898c60f0b9544be1fb83f3005944b635d86cb21be44ae35d869f0bfe1b72894c3eb2205449e37f86f69003104487487a50caa1ffe38e87ff0b611dce2d88255100220cc3b951258bd2430c0ec51238a6614dc0ec47db8e321f6a3eac8330fa944861fd911f87f200b288ec3f107da00b288dc6db092312443ea51198cee445e0498385020a00b288ac5f30479444e133861ca2231fec420510f8a6a14dc016510d8d42143c36d510b906e1eae40787aaa2131874883c83110662022386c70d0e6602ca882d07b100d440e2fa90c0907720fc38a87d510761c7441786cb0c96134a880c5f921ff1aec36e50fd84ce187a87dc5310d1e17ac2a650f98a6217bc86050dfa1be20ea38bc6bb0e2d1fee41187faa1ef083c12a430f861e16c287ac7fd101e1f3a879c0dd04f11c5e105834d0e2d1dde2d887d9101e200a38bc6e310861c5c3bb825d04a943c60548242889b16842d7861f04921132877c20f050a0c62876c5d121d71ae436546db8d761b6a874c4d30822439e3e9883d0f4943960a58312a1c7083c1318254a1c31f4c86fc83d105d43764078776a1b703d408c41d7809e075a86cc8050e49435e14c867702020bc2161c03d03ea064c0df42b98572198c16150d5809e07dc0eb40f981f603e433b50d3851e0c82868c28d05e13dae7b483bf1ed5433e01d814300e943360c981bd03761a4c15e50cb832606f2864c05107020fac1d850c7809e084c0ec50c5a182172c3628166a18707dc0fa823ca0e741cc86183b7076a114c1bd842ea1870f241e5842ea0e7116483950c18d8e08542e550bf8c260fac2e550bd809e07e403a50bb87de172a85cc635092942de02883cf00e942d67be86191ee142ce29986c30d5219da858c16905811d6e416875aa15b07d485650af828e0632856c04f0326076a855c04f03ee0772854c215048605cc19350a78d8217ac34786d0a14b0f6403a50a380d2131a850c499097d427e35d82850d460c6484786dca13b424428f509b907a1f82248c715107d122e245806d092141d683a84eea11b14a434585db2119426614782c0a12f1f4c24d838f0e3a1ef4256454b8a62152a84ac323064a198c2dc86d6a1271d2c40d87368f1f1b042f883ef0dae1984276471b8e361e3a848d07b0fc1423e41f878590661e12846c1a50a89422e1ea8596a1131aec3e987d50e3a1c54417883f0d96166c36d5087842a0c92842c29506bd420e2d8883f061f20cc400430d861e01bc18650818d3641fe34083010d6541f635e849b09a541ee41e883aa0f313b433a8326a0ef13b483ac4a5094e00b2839c381077141c635586fca0df140c1f083a708911646034806f04f5163e2c780730b21) (ReplayFast.packedGroup 6 0x4a1e0dc85ef0aa54a1634291fd21c243d2941c59f21d54a060b08326a4ff0fbc92d527d82c249c293dc5f30dad42560b09094a4f30be43595277893212b293ac6a10dbe42442905273842a0c82938c3ef09e613b2937c28f0ced49b61e381f32317462c23d526b907e1c5487552698bae1a0c875526789ee1b5a046c08d0175499610a90d2a4c706c411e52538936494a930d2570a41497e1bf8396a4bb1aa430886f4a4b717d40548434a1134224269859f0b4e43ac86f86daa4b31a348cf52538d0a483484484d3107e494a92bc7e30fc21c5483d90eb0b361b6a92ad07b09a6494e2d386daa4a315b41d08562a49f1f6c26a524d8f8220e2925d1fd08d649268fb8838a48f17643448499248b0e3c256840d0f561f0a921c67d093e48aa920c6110d520f341ed8562a47f1844354856b0ac607ec2cc523d83f6075a91dc7d509a548e634291fca46f17ac34786cea46b4334230523390661abc918c7c9103948be17c82baa45b1f6c32c52098bd64822915c38f242948a604580b4a44f1c5440f52258296133a2c9c2070b25488e33e85710d61488610a9132a43f081c2cb516ba41a45aa90ec79b0fad486e33d920d103e1aca90cc08b0175485e2b891a38bb2468a90ad1e321e9484e0dc82baa42307cc0f38812a41f13cc217520d8faa1c54365520b871e126434484aca4131a3c2a55207811602da902c3e30fe1480e2a09201895a47fe3e087f4a3fb1774875481b88d6206a8f9c67b0bba47cc87090eaa3f7036405c51f989ee17c436a51f78e32147a8fac5f109ee1b3a8f9c49f23e30f8c26951eb840a164a8f2c3e509a5478e25691c78f2a1f5a8e2c67f0d5d46b61f184d6a34f177489651a3871e15028cdc20f063145ee1028596a2cf185437a515d81ae02e28adc20b0b61117e2de845ea2933f0c2ac9042a24f0dec1da51258ae21aba87ac3e320f9200635e8800a1e300c48d350ef8d8a4572226c609089943a635e90e8a1531b1c85450cd809647aa84fc019234541e629590f4a0eb47648bd46cb8d721b2a839c04f224941be3629074907b00f486648338d4a456a416c6c322911c5e30387169057014483948238d8e41e2410c351213d206e300906e903310648f248138a56478a407c6c3238d203629591ac900b080c8cd47f98d7647123f8c6bd22cd1fbe2fa90f08fd71b0c89347e9869e43ba3efc6bb0fd115062948540821f00cc087455b8a56156a0d4c035035106ae01a81aa834f00d40d34393806e0e4a1c8c03707210276018809c813300c404c409b8062026a04fc031013d047e022811e823b011408e40b1808602c2059c0430165073e02381ce839b011c0e641d1808e0742088c03302210eae02483aa875301241d443ad80920eb236fc6bb0dbd1576295855c8f4f20cc3d347bf90661efa3e8c8330fdd1c9e41e872686f320f41bc4191907a06423e4c83d0ff11eee41e87c88efb20f43be4013900a004a3ccc8050f311da640287688ebf20143af4731900a1cc239cc8050e711e8640287ba8f3f20143d0471190361c423cbc81b0f2d1d9e40d87668e97206c3a5473f90361cfa3c8c81b0f3d1dee3c8877a8edf1e443b747c58fd61f423e0c7eb0f891eb63f587ac8b63203c2d847a3901e20323cdc82310411e5641187c08f27208c3f8478d8f1a1e6a3bcc78d0f451dae3ef87788ec71f7c3b547618fbe1d82387c82d0e1d1d6641687948ea720b43a9470b90561c2a394c82b0ec5196640c86588e4f204c32c43798f260de20c8c7590321015e39480568e431c9c02b471f8e42015a389c71f00ad004e38980128e231c44009470f8e1e004a8f7c38f0bb21a2420980970486067c2a2513b8d7644ea18cc6bf06311b8e35d86e289af1af426b44d38d7a134a26ac6bd09a9136635e84d88a8714a42a145458a5215128d2c04d234946c636191b0a35f14cc8d751df88fe477a8ebc5e723ad450e2fa9142a10f1b1c843509b8d86426a898c6c3226147b60fa81d6a1b700ec86d5115842a445289bc04d226d4436302910ca1a71b1c86950cb83ea432a0ecc04f03b1076e02781da83bf013c0ef43b580a20ed21dcc05107710ece02883b2876301441d843b780a20eda37cc6c30df11bde36186f68df71b0c37d46f58d861bd237ec6c30df941c6361907083bb013c0ee41bd807a06f2275c6c509d513a636284e886531b1c19444ef8d8a13ba273c6c509cd13b636284ec8f1f13c43c746d38d821b4a0cec53703390e1e29a83868177012c05d456b8a6615aa092c04d024904a60268128824f013409340b9809602e205ac04b016902de02580b6815700e4055411980760462091c04d02451536298854c8aa314c42a845698a6615a22b3c5330acd159629985648ac714cc2b141bb807a06ea0e1c03d038506fe01e81be838300f40e04399807e0e621cbc03f072d0e7601f839c873700fc1cd439f807e0e7a190c6c706410c8e3638322864b1b1c192454f8a62153a2a9c5310aa51b5e36086d68dab1b0436a46d18d821b42367c6c10d9d476e01e91daa247013c891470b8e16004a8f5c0b5011a023c2e54ba780ae043c39e8720967b2cf456bc26304ce2b5a59ecba704ba2cf28f4c3b50a6a0e0c33b40958b86170404a910ea3cf00a401083fca3cb114424651e38bfe1572287ca810a1e2a7a8d1c02507ee468a8f0c21502d6)) (q (ReplayFast.packedGroup 6 0x10d25bec2b502312d7e1ed85950aa6165c3b5c5e30b291d3e349855288cb1de43a7445f88be11922bec6110df909ae390876b04d502769ad809d1ef615f41b88ff68afb15f4039806d0c2e09e22bec09d24ba185c5af90650afa1334836806f00d24d925afc09d0c2e2d7c7fb80e504f201bc266906496bf4d6c04e83711ef515f69518596813b02741318ead16fa15f49ad925d0c2e3ddc266806f029604fc0ee85971eba3bc47a08f7d059e2d842ba8b5e9d5b1aac8b384c696fb0dc404e457d813a4d6c2be8b7d0a3a3a1e2629052898f131c5024b7da16a0f6c7bb457d8afa0f5c0398071013a098c9ad8b7d0d560c447bb837320252df61ec83d724ba459c5bd935f16f939fe03993128afb027413184c78a06282204ec617013a11bc8a4809d0876497430b83b7098e124c07280d91fc2111c75644c7813a11bc21d935b0c2e3dc47f4903d0316111c75d80d7016e09e41398e7f00ee078410281fd03ee080c10f8e870132416c7ca8fbf201a42ac397409d8c2e02741ff8475229215f47f490531e66131a2bed0a30af94526036807304f23fa41eb8ff0a147039424a457d9fd212548518ff0813b4d6c30b809d0afa147473f5067a292419a73fce7f26ae01b403983d704f23fa29abc4c700de01a413c8ff51fd24b9e21384949cff3fc48298e4d1cfd15f67a780dd0af939fe06e86c304e609e49a9822f00e6185417a8494813b4d6c30b809d017a062c7a7857d84f201cc03784cd1eed02769ad861726ce15f473f8e67013a3a62799c06f25cd1cd608e800f0399027603c80b30e6a1cb404e821f04e539fe2be86170a3a0dbc73f82031e661d547588e869e67080c75d8eb181ca09e273fceb10eaa39fa2bed35b0c2e035c13c82030afa39fc1b78e668afb035c30b8279040607dc0fe820503c209cc10f935b013e1cbc2be8f7d1e663d047ae90ab8eba1d9c0c793568afb035c30b827900de01cc0c4851d0afa4d4c7e1c4c720a515f601880d724ba185c8b386ab215609cc13c821f00e601bc0f0820503fa027c2668f990e5e3f0c833818f0eba011c0d4857d0e454d9e2628ff0a6b713149ad925d0c2e4d9c036806b01c2165c7f890670c32414a9b3c4c526b649749b08617031a42bc037859704f2419c7f8861906da40329b2c2791fed49fe279927ea6c70f3c1db51dd8c2a47729afc57520cd4d6e92e935b0c2a459c37d86650d56185c9af826301c64d8c9ae818d00de051c09d81dd20263c747e182cf13fd4d8e071936180e206329afc0e326c24d7c24a536180e60f5c13c8ff0a6bf11f41f5935f04e6440c1ac535f9fe24d760a484cca6b7185c8bb51418b7e16cc8a0506da0b21864836535980e601ac249470d80fa1c329abc1a9034e15bc17d81cea2131744884535587821c8a9a9c0e509264d460398278a69f16dc2e4823c885317cc20dc6910dad0bd620d84290b950bb617a866905d94cd606993348207040c33b4197832e06fa2a3c547037d4d36087800901310b6e17282db0ced4d2e2108396a693114c1d841118e921cf408847438ec21d0a3aac0790ea94d1e3968734a68b01a424652f5821e4bd408f475581664d1439a415781e2055c08f874b0ea94d16396809aa687020c06980b6a68319cc33282f2a67f07f40df5109a21243aa99ed12f25e54cee160933983fe06f299bc0e1215d4546097932901e21cdc3a5811e979300fc8a84aef97920cb45774b01866e0cac5805335810602aa999c4ad0f7e207a675c49f093233aa998c69b09fa12fa997c59b21fd4cb6393881ca6571b043618702a65301f405953278e96047276bc033006e00d476b532582860b02991ce351bde1564724532181ae460c866531f85be049a98ec49f093233b298dc2df027a0c4298cd31918361a3467f53198cfe1a045f653178d3e44ac888880ca62b083c12c531380e20c42893c3c9224d4c463cd8840a61f063c0d3530d816601f46ca530b846606f2984c0d704e14c1e19d832f06722b6a982c53507694c0e16e9298a603085496b92ff8cc644ca97ec4990e4d4bee24c84b0a5f304ec09352f7821e4bd639e8748a5e7184c2e552f18d220a3c36885b922654bbe14a82f0a5bb4b7495052ed86460c9433485bf0ded4bae14a835706454ba62ec92c68e631cc43a052e780d209e2972c38309514b8e1f18412a5c31a5c36f519da33a027296fc0fd02494b7629087bb0fc14b6e42288390dc21b7c2cd864921d54b6635583570ded4b5e2f986d0a5ab0a5433b52bd8d2e4af2969c69121314b460cf8542a59f06943458542a52f1a443685295a52a4a5c36852cd852e0762965c6930ced4a4e1ab82950d564a4a964c49b09a94b1e1c78544a58b06e416052c3837242a25f1cbd708d62f8a960c2ff0d654afe89785caa4271a4c90952bda1d6437c36f51618df21bec3349160a57717b495cc6930a954ade2d584d2a56b020c01652b38272048a958c1b90a994abe0e591d30f071e0c16a52ad851e0c8a8adc60922b54aae3cd86b2a5531c9c41752a784b6450a952c073254701bc26752a18932130294fc67b23f94a762e48240a5370fac28a529983f2077294bc5b30b7220b294ac65b0cc64a4e37b91618b7e0c820b2c16502c60c7c8b051198dd61b9c88c90c0a5230524267806d03194a3e0a38310a51b06e43f7528b80d21252944c28f0579) (ReplayFast.packedGroup 6 0x16063814f04b614c429a839d0a6604cc002872f0e5a1cfc087800701d60d942c288ed078a102c2bc871e8b0b387498d8d9e800b04cc063814f04b614c429a839d013200140048079021e1d042c294091ae91616298853311da0f1420590d90af315e42c28d328f2f35b47178d93018e1e5c04f84071d6238fa3cbc1330f2d004629985311b3a14dc10f863b11c607640088d6d1c5e364c71f80c7080e04cc04f87978e5e1cfc08780eb06ca369c98d8e248023502c6f680cf0ae600446f394131b1500460678573080e00422b9cd551aba04cc2b94011819e00446aa8d83008e07a40c490f0802314cc09980111aba15ce02381e921b21d04087836501d6358c98d8d568023027c397873f0f2e043c003801121e20e4c2c085731979330e0a584ab87ae133a205c8ed0a6214cc67b8d351a4a32dc69d84ab0bee0f8c26c840708161c72476c53311da33dc1c78cc3197715bc65e48ed8af615c465d838f19e9237629985310be6197c3688d851b3a1b5c27b8535073a170ca0d867302e602840bd8233058223746c088ed06de41ca6f8c5310a6637c2839c5310a6638546e793e9055a37c66038c0b0aea30226c0c65f0ce60b04476836f1b0d23b6338867304060c4c02d813d020e443a46ec65f0ce6361411985f30dae05ec16085330a621b446ce84f70b8614dc10f826d0c7641cc46e812b026e04cc1898d8691bb14c429a839d11c607b4a0588dd1b02364c6c58d83231e363a46ec5310a6a0e7447181ed0cbe19cc160818b2842011c46e82ad1b95238ea088e2f078638fa46ec5310a66011c47688dd11c615c46f841ed83da46dc6ee5421a8161c8486c87610e825084156810f001e069aa10c65f0ce60b041b78dcf0626052c6eb541f855a4c3a8c7c53f008e063c067918e9b3b18dc2c74d858be6197c36b85c32836090411e8173014205ec6c24d95826636426c2c36f1b0a04cc2628d909b0b36541b88d849b2b3654039806f03fe133c7064d958ce219cc29885370cbe06fc14f82bd283e041c887805b1b3a03b40758d949b3b043c39d874706e20c446ce82c50239507e1b88365263637da069c0d3283b020c05a541b807a00e41215419818e505e03d8098982b14c429b933e98233054608541585520a9c6c05325861a4c9418841ed83da07a46e55411878e0f14714518d831e46326f6d40b1b1e38a46b38ded02660f140639410a82704cca08c04703d2503e391871f0e5e4d3639e934ca81b10ac1ce540b806600dc6c5540981ae09e2a03c2b527c935c602380431ae118669c6861c84d7186413541f183e237fc0f28df083e307c40f48ddea80b0f3498254039b8238ec28e8e46823f1d3408f540180d601a418950ab80e201cc1894cfb8b9e42aa67bc5310a6633ec678ccf10ade33da60ac56f18294ffe2988533040e16540388312a7cb14c429b93e49c13382470284071ac14ff629f8dbaa7f701240228da0a7f31bb438353f786022f4a9fac5310a6e08040df52038bb20e3c90153f389fa127c26a53f18a6214d41cd53058a664c12135c24d04d54706353834923a6072c8e053ef88420f441cc53ed84da081c31f53eb9c2a0dcc6ff53e99b9e14fc70252e781be4b9a9f3c0df09191ca63948712a7cb07fc0df4e019b9238641b98e00a7c707dc0ec53e18dfe44c29efc0e509254f7634786d6a7b7057c0ad802ca7b317e434b90fea16b1a4c85a4561879e15829ebc5ef0a9515860fd8560a7ab0dec1cd53d3827e0f3426553d18c1e09e29e7c1f903b5436e09c90daa79b064c0dd5331893e4cc29e5c29b04320c8291ec56b247a158a9e4c5530402152a9e3c5ed072a154a9e2c5f504854db633e936ca78703740728432864f05842798326a1231a5c8488520a78318cc31585ca906319d441853bf8b92086410d906e8fbf0d2c3ef82ff255621029dec35720e14e0e1c79382a7771a8c87f5105a20a20729dcc3ef09cd070e0ff81c2a76f009c0df53b58bca4a5a9d9c81d0d654ec61b786b2a1131a8424f90888c8f0da435946458c8e16cc32248338a5620ca9d7c67509b6138c83b8328a75b438426c53aba1d643848f253a98fa647929d3c69b274b43ac91386aea7474e3430d52338bf614ac2ba9232a74304f4093539f8f9220ba418c4ef07f620c28e1c6a123854e762718326a73715ec35750bf8a6642fa96ac6c725a94e66420879b0d5d4e5e37f86d0a72b07f41385393a6d61aba9c8c6af2462156a9c7c29301f20b029c6c79b10154e2e14a8320a227175488953898af618729c3c5870c1618f29c2c7f30fb14e0e2a0840d27031eb43fa537f87aa0e7a9bec27f0e4d4dee1c4840ca6f31b0c3559377851a19da9bac6ad0ced42ae2fc86970af642ac87f5373908621043f9879b0a861ac4917c19f245d4dc633482baa51b4a3442147d18fa220229b7c57b0a864dac358536d8af615029b5c7d1103d4da63f992d0a6cb05249afc0e303194d6e83d90fea6af0a4c08a82bca563091412081b1042e00b2951c56f0a814a363d1861ca29308549465105a0f61b6a848d0910db541ae2ac906aa16b17bc95850aba20a186a836c68521d53fde245849501b2119a7f4c25303993f8615581a69de3040407f867688733bc438944318b6616f4219442d887216dc218441f885a107c2e54f95853608648994ef18e8e0472756c5b90b92))) (q (q (ReplayFast.packedGroup 6 0x84c93154a5827a0492a51c56d0c395286131928ca93f03d4092531fa63e049c09c82bc82cb0fbc2f38164a93b175c3418542a93715eca3351218cea0a4c89084eea93352549ed84e909d6129c1fd802ca92f07540ce5495894a0fe4273549387de02a4a48c5f5086d519e34e9466a2070fbc881548f807a019401d806306220ae2a46d3250575522e015838328c952260d8819ca90f0a3c9105485a90a19d4273548589d6139c33084a5057606c49ed54838bd2520610a823ca8ff17943f5947d8cb61b42a3dc2070b314a362fc85cf27b215ec946478383961e0ca3cc57123a551de10a938aa8eb0f3c1d8515984c64562a39c68b0af6510289cc5e907ea44e299fc5f5278a4cfc12051638be608548b154718ade474a205c57b0815510617e869d0d614cf6299933c82cb1b1c0b2480187c62002841c6bb210517162e29440a4d71744935476383d21d8a158c14305611f7e34b87dea4eb141493a51e980a247a2874c3e321d151be3429276879b07a41e65375a2464dd25afc20716bd4e7626d939ca8d713f48b5521589364852915c689245520f60fa883ca8cb1844a35545d8bca51928cbc04d232d37d609a8df4a59714c4965541f83c6507a6c1c1431b054fb62f493ec8eab02fc3aa4fe183d63f82911c69924450de62968378832314bc0c853dd8bda4f729ebc0dd28b94f5610093d6a3f7115c8fd45478402151a987c1e3261d4db62e7936c96fb050c5be48338c0220ca9c3c5e3270d4c2e0fe930aa63f04f498f52118d3e4842409c69f1025203634f880c8fd718343f547e98d7e1fa2407c6ab101d0f261e493d4a8db0f4c9f8457d8d5215f2943c693250d47b60c991eca19700f4865546b8d5248f2a34c5870e0d420e295908322555106081809302cd4eee1ab938aa4d749ac9dd51758526510288ed11d22ea0564899546785fe1ac29eec4f727b945e637f90a6a1df02a429883ef21de10dc2e5815b02be0e548bc54658dfe1b529e3c69303721fbc9e38217042600b414981150581518e1f784f309d551861bd8562a8bf1ab42b5517f840645faa2ec1fd046609eaa2dc1fd037551661ec863928af08142cc477f902a1dfc16a53d787aa4f5aa2ac07300da08cc985802301554ae60dd92b90379514e039806d04e106a60c781a8a8a301cc03693d0a40f036422b9206a89f080c7998310a89b035c914544b8b7e17242335449a47e163aa23c5b30b7e08f2386c70d0e7536061028d80a88b024c04885caa887038c24a5441852200b2a1fc0e504e950f622b80d9091950ee30783eb0bce172a0b1c1630059465e09d9196a4df1b1c937543989ee106aa1bd221218250d60ae8159221d50ce2f391df2863035c866542f87c21032a16c6b30ca212b2994d1070c3d0ece1e583b2a1274ca407890928e8f1ccc3a380b300120472a15c5fd04b150a62f593dca84f49cc2f986630dad509686986910b721b5a951c51b09d548ce41b87f30a89413e2e792a28d4b1a9491950419d7e413c2209040a847182c2b15079874e15c483c411181d60442a10c13d05be048aa09c06f00d60632081c1050205504603c9410879b094c1e65411817e026aa05c073099d454611885ca82af00dc1e190d880fb01f4060812f22a213fc0ab5409828a132a212c3d1084a0e5a1e6c55903a109161e6935c847708ec2dc8244a127424c08e5375804e075c0ec829926e94f5e2a48594a6930f2c9a453cd87aa0e6a9d4c1bb27ae06fa9aac14b09970f6c26552cb851a4b2a1bdc37b07920e5a9a6c0cb080e026a2c2c07b0135044609681110b094d2e03c80bf01654c6e7788124a607052c18842d985c20b6433b48819106220403a46fb8c2a1bea916c207062546de0249354a34b005400c8074a33b1cb49a650b987b242e215bc2070b290ac608c82b1056e19da044c6130ac9021e04380890b95463e12980b0a18707d49e6472580661c92852c13f25bd41ce1e180c5080e01e48ce847a9d630f5c24a4e258c2a1bf2701c37f073937d607682ab021d37b609f81248ec7011c1e085590e421d8c0e74de18056009c1cd80710231373e036806b073600ac0df4da9820204926c7c0fd234906ae0f1818f0355362610381ff0a99361e034806d0995361691684d89b070adc1894d8181ca42926bec3d12695358e348868f037d357686181d89aaf0dbc1b88df49a770dbc1b28e029a6b022c8874d33809a013c9a04cf789364ea267accf514be0d0c5244cf5868e0d2c5194cefa82a373c1568d8691db41ec36f440b8aea33ba002c8ed000a102a65ec05f00b6133a476c5f30cbe1b5c2e1867302f205dc1218241182a038485782bc91bb0aa409a810e8f2f04b42c2c0eb0239102e2628dc0800b17cc2e188dd0486361460a865f0da21b5c27b84f503fa001415a85310a6a0e74205857986de3812205c21f1b0a14cc29885f30cbe1b446ce85c311ba090c0fe8c150dae13dc27a800502e20ad4205857280230044397457386de3852205c0370a6614dc1e2836f1ac236a4063807b03b202646f0872f008e07a4008c1890e45001614f85330a6236740c38535073a19cc32f821f02fa502c15e80110f2e00146b283c506ca358c9818573017a09e2002c5310a6a0e74a0580051b16102c1b28d8888170f14063853326364c0c6be8d83008a04bc0f490f1080e363c85183d71b21) (ReplayFast.packedGroup 6 0x28d450c885508ea0c04897848b1aa228da352c5f3042a001436185cb24420a7413e908706823e54a43941b27761dfc86a8f33023245bc0be80a527ae1a9413c8a6d143a280c10286190a9a29a2352c2ff0cfe02949eb827900ba081489785650a9a384c3c18a09142228143528a0e8eff17cc10a80050d86172c9dd830d2836445412080a5014243347e4912f005a1dfc1c08a6d143a280ca328d469f93017c00f95492976476a3bfc2ff0d3a0c3433f912f005a122c1c094651c263f245088aa715721af424d877e9f930bfc6a38a0b140a11d46a8c4ff2015351e17f82631a8e3f247528fd1088e29ea263c709042a17cc3d68173048609040fe81710d9a4eec7998279062201b407284cf2512131c5218a35143211d41809006898f1c243d686cd02e208549dd85f302e6090c12081fd1e660c44944827900da133c02c8159033e0574a0d80050d8619fc34e82ff098e29b4501936f200629a418e81b32231131e3848215277617cc1208f33048607f4188827900da133c02c941b000a19fc6a886110c2a1bac2cb93cb27520e248018a0b098e4852801c2ff06923ff2709ca2b13fa15745144d51a3da085436185cb1aa206cc016837d070251949c54d5185fe1a740cf867f032e166493983410dce15946a8878314224dbc506478384fe1e0c5588d47155d1e0e17f869d2a0e1e0c55c4d5194564dbc51347ad8e1208549dd80050be61b0c21494290dae509c33186eb2266172ca6a8d51146a290c18687ad0602400c1c78a3e8f5b2edc3d68bb49aa3172ca6a814f061a19fc17f957720063844709838f15463544513557794da28745348a030c33098c2fe8618aaeb0e3c689550589325412ab9c28d242555c6a94956faaa612b2ab6c571198155ae3ca86852ad30e3c25655678b0e42d2ab2c13d22ad558e85a86371b1155861bd854aaabf170433b512185224482aaec6130ac5556e1a28a168e171c2c39555598a1247427e7d52d1f9d555e1479132aaab0f1c39155538ada0e242a5555186be4992aa7c35d05e1553630485b0aa97067c12d82090479552602780510ad51da60e687690e991d4e3a4875302a9551e17f94c8aa8b0c0417f8bb8aa87550c4fa4b95965e09745ca554384ba2842a88c49b2a2155061f18410aa7f0584a43552daa5a3f62a9ec19303b154ee1ab92649ec70d9c1b98f62a5ef4bdc08e5539806600dc25a55378aea1a64358553586ae41c2a99cc1f2a4e308aa98c46d285d15168ff8544aa5f0424258552d86d23d2a9c0d38125c5196625687c10cb154ae29586010b6136263499287216a06e496292131b120f5411d80a5219d54a633f951ea96352c488945698d5a15a2a64c67f2991545e33f9516aa4f0e3c9b65525873610b2a91c14f09d554862f89438aa3f1a6c357551d8f7e12b28c9d1930a95546e0378598aa33173c2bd861aa9a317ec2bd85cf071e11b49b687d18fa2186a968c389101610dc3c992d12a191eb62e7849b0cfe0f8c1c794d126da053c3fa87ad0f82104c25a80970212060a845c28d250e42d496592131b121ab484554a98ada1ada3c4c7891f8d51ce2b294a90ad518662e7857b0c3251caa8bc52b0d3252d2a44c29129111f7630886a90ac91e2635f87d70fba467c3c495158b5a0c62955c67f2555544e9e392caaa230f9426c550f8bfa53c2a44c213291154362db85c90485542e1bf9502a96f52dc0b35509807a00e411d55078cfe0e3ca4d936b26d9537e29486bf050a537a053c0a7014602d2a80c1c50ac94b2e94390b525960dfca8055058d361302a81d287216a54061ea8396a9ff0fac21a53898b9e4e22a7ec5fd0af6444aa7dca5d068a2852a7cc02902cd53de0818166a9eb2974a79c32d13f14b1634992c4a9e30e3ca6d50bb8bce42ea916c13d24591dfe295877ea9df01bc0348270a9db0f8420954eb81ba02aa8e0c16f0485451e1be83fc9b0b2b041318a149aa309fc34e849b07c636126a3c575238131662fd91468abb072c2ae4c1980d601a41884bbb9776306417d8c5897770bfc5dd4831a77e20c48994d3d9aa234f42b88d469a9715ec6a554e98cce13baa73cabd148e072c50a54e58a561a9c3bfc1cb0efd538e3d1861e9f8f126c7e354e18fe61eac8f7536f8b9e4dba7e3c3e309b13d467e383711ea1537e34e932d293553763f781fd27ae09e46e780e50859536e2e7857b26da1f4430e54d9a842048c08b82bca9af16cc2de842ea9ab0df41ce54d384060c421e9c3d30735534634485cf0af6126c1c783e30a824e1426c54cf8bfa18729bdd37b0a95532634d86b2a97f5324a5f8b3ea99b051408c54cb83f207623e4c7c9100d48d62df85c30b9248d2a64c26704ba2ea2a61d4c306ce0da47a454c79c26384439354c58aea34e2a61cfcd06d63d52a60c49b09b10e161c284a8a97f098c56c54bd80da02d22afd0c30abe1532a5dc39727174f242cb854aa0e34e2c2df9070a463291c1a48a148abb1a642fb85750aba48c435854b9a2264e34a3354b7804a12a2a5ac6bd093620525ddc301177552ce2a6908b0aa552c69c686aea95f0c4415f54ada77e20c419454ab8aa64f240dd4ce38d2e1a84671523ba386127c285923b107d4da63ff8806a51b15ec33e85cf251a4f6412d884326d208f2a54c3cf0b31529e2f48642a397182c32091cb235d4dc632d9370a4c7)) (q (ReplayFast.packedGroup 6 0x52d43be871b28561fa42d582d706ea134c3f8807c8c9f19fca6f857b0b9e2d6413185fd0c3a202c3c987950f36150c25886b7033e04248e744c78c9e0a945538709098e26bc19689f4935f1b0c2f98a9b0d1e422c352c32b1455131e38489af0d4a1a3c2f584c7065a2be2263c67f06860a1434e82ff098e35440a881530fae48142964a9b9b6a13f454d46a58be626bc3478d472a8a35443eb8fc7240a05440a9852d06562ee2296c49b0cfe0d0c142869d140a207c40e87bf296a1df4a9c84b10a5a14bc16a82d7008e1a924d7c9af189a1eb427e8c3e935f126c33f8343050a1a7417f8a05098e207c40e815102a61f543df94b50efa4814a9c84b10a5214b429782d7135e1a96387812d2329193e352864e96af1e8c3f3464f854a193c19689f08c9f0cb433f85d308ea0f8c4f08a11271a193a5a7c5f70aea1a64a5848118d1e17ac2a946a5854a1c2436185f30d4a20443c18aa30d1e422c5a7832b16a12d3e23a85d31422202c6a88301144928461318c468f0719fca93857b0f061fcc32888250d5d204615286a50e1220446a38b5706020bfc5da481188ea20445ae9507172520462e9867f04c617f430f94f1101631143c4c79b14091a9623a87090be6174c361867f09360f8c6418af50f0613f4352864f141a1a3c8458a1106022d3a327c6bf041e098c2fe861f1012204418787190c9e4ec429246a58cfe1c246418a0508ea2bd427e849b0f061a946a38b5706022eca352c47515ea13f461d44c789361e22152c2a5098e292c15284c70d4a2962633c46b09fe2bd2352c2a5098e294c15284c70cfe126c1f184750ba6279c50086a504ce17f40a7861f1016202440887950f4e1c6425884110a4a042404b8c6695eb1f4c87a483d86de1492263c70915ea1aac9dd92eb06ae16e42e182190436053c83884fb1a22131c7098a6c898f0a548ec8159029e1a3ca1492d5183e05c4016907506fe154c41e82f91aa21f5c2634e1394ce4b243ec87a314d2280ca7e89e89a2313ec14a91d902b2053c688868f28524b5460f8171005a41d41bf8553107a0be46a887d70fca3f1c28f8475154d344627d8d11154e36d63d68ab09a23174c23a851f0fce1f8c3f987a30faa549c7e38b93165a0974623c5fd0c3d307e01f803d0aa52bd63848af5188e29b453385eb0d1e28d424d867f0d3a0bfc3598d51103e1f5c3df84ad0712152c2b68d111f2a307ca554d11829e13644f485a72971311e536867f188e2c246168ca90af652e42fe8b74988f19fc24d8c4705f20c0417f8bb115e630bc348828f251217542bd82bb18cb04240cf84b123fe150a623c49b0cfe311c5798c2f0baa15ec35b8825103e1fcc3df8543259e12c40cf8bb102124b4a623c49b0cfe1a74359881f103a1efc2588109188e31944f483371439319684c819f26de29a2623c6cd0d220c34a63827f14392bd63848af50d1e17ac6238aa70e122bd434785eb188e2d5c17f8a3c96af1c242f5868f1aa22d5a623cc471f92126c33f8d511c261f5c40f8fc70f7e053c2568f95183e3192623c3e30cfe174c23a8c8314220be418082ff1432126c944810909621e545ab4a118cfe354435b87a914212bd633f8d1115ea311c5978d230d3a0bfc2f0838f0d66209440f87f30f7e4b1c25b819f034a04249698bfe95eb11d457a82ff1b692bd62e98af5188a099ca93857b0f26202c3114db588ea174c33f869d2a0e1acc596882504ce1e8c30f85fd1725344633f8db51a22207c7098fc985fe290a709c67f29921acc34e8c3e9a23126c3ea87bf240a12b41c78d109b6b126c33f8783190636d417f8a3e9b6b19fca6486b30d3a30ea641c4750ba60f8c24d8825103e209c3d587d50f7e1c642088fc70962149404b814f0212319e0c3817c98cb0e24a554c1f851e44cc10d867f096212b4084838925124f2460c928f015605f23c1c67f071e4804a9344c7a592299a152c7090be61b2436184c7054a1aac3c1868f2596307c5254c2589fe474260fc21f14b219fc23a8b570f2a3544180830506de2f1419f852509361e2c3f184b10e7e1f5408780ed1f8d1e0e5258a5908ea1e0c292837114aa543c50047838fce1fcca938a54854b131c38485f30cfe0a94347878318ce318460f849b0d3a0bfc3598d51103e202c3df84ad07124a1c2a5830d177e15b413f9517296a31942ce85a31c16490430e935d06e236d23c1c68f0be61e0c6418c2505fe35443eb920518f51e0e34785f316ae35446a3878296af11d42e987a90fca202c29283710c3e188c2d38a118ada4dea152c7090cfe28446338c61183e318c24d869d05fe14a4a4d936f103e067c3df94b5096209f41528109177e1a441604a119c26284433f8c8b184a0e3c34e86b31906207c24d951c942311d450883711f92308ca878b569f93174c33f869d2a0e1acc5b688250bfa538a709c2ff06de28446124d518cfe1e543cd86b70d6615b432891929a8f10a494390b50372540c1bd83d5005651948bd921f175f08ec51bc17b0571284633f84750a4a1f9c3f287f30f3654cc502c69d25811eb624d922a8f070c0417f8bae8eff42ac91246a594b2292c52986a514011c767a8836306ca3d0a352c5d31f8e11d413185fd0e39131e38480050be61b0c10a93bb28361eb436684c7290e421c9108f95061a1bb437386eb053a172c3528a43147a) (ReplayFast.packedGroup 6 0x1aa4a8054f18c164dbaa71c67f25f5499e2f89266a9bf1f5424d84d90b5652d2954c529255249a2a6ec0d92199157e32d855ea4a3178c2c39250a6870d5483852b787de13c487e866109cd423e1a8828509ce13b427d814f211e1b7a928d5610acd11261f0861b24a211228cfc835105e467c89f92b69de33bc40945207a686481c21a54db87b21232935c5f924d553568b8908b1082168c8cf536d8af64e4c9b652178cfe485a847d08f0631531e35c8815233e20fc41a932ea97715d42ad51c38d2e200a3fcc7f90922470a845c6bd0db62104845883ea97314cc2c78e54a9631ab4aae549f893255c287ec5f121f9524e30586ad26dd12ce24c867f0f2a1e6ca4984b2a9371bfc4075493aaa654a2a32d19f0fae134a8e3c4b1238e134aa30d43108c11ffe30483e10ffd1be61f2954c8def1aac37b86f90c2a14529e4c5bf04814ee627993b88a97178c2a5532fa65e43aa1fdc395070d057e0af83fb09dd4ec62f48240a5071f5438a928329814df69b787d6a6f70e24a6d536f8d3612643e6879b097e4944a94535d89e6524a9adc16124414d4627a945ca6674dfc1cf83d10c810fe62e483f907f6506c01652f789ea10a2707ce0f1c161c9a367c5e50dfe1b3a7fed4c31ff9490637c92410df94b4e0b084f52266172427652aba5562102968c03d00760b02963c69109ea453a960c5111c4949063068708827304e4a4f522f869a41c2841c5ff210547fe30591fea45717cc88a86370a991dce295860303961dca8a7c6d3229e1b5a88dd11b21e947569ec91d52a4d485610b85caa3ff161ca30854aa39f4dfc1cf83d10c7946563ed90f4a327080c9475135898a404a87ec4f10dad422e8cf87d5256d41de307847f0c8141d62ea90fc91db23b440e50718c0e43fa80dc6ad235d405e0b09462a00707d40ec4fc9a6b620ba710c70723f10f561ea93f09c2744d480d4d5d8486064c6ae4e1183ee09c23c7c1610f1d36d60b092ac9a8f01b49a84d118a22459a67bc4e70cce1bf2648c16120ed322e2c3864099131aac14a93bd06ae47649d74c8389e6313428880a723bd31960b08357255931362f3847f29fd311e33f9333140930fe23f83eb086530ee23f83eb24b5308e1478215286e1fbc0d8911c96b30f441cf4b0d8212053c0bf4af7a0520dac7f544c781d604b497b407d8e1201f427b84c7285217c4a1c8af714560cdc4fa4af798461aac2f8943909ee02a45ac8a2b06020cac6458af70ada15c45868c90984717c4a1c84f72a8a2ee61868af8898f1c2427b9429098d2d161338273098a3faa565c0eb25ed25064a08a04898f1c242f89439098e2b2c5a2832b144d2d762378b4789fe33da5a2c57b0e1217c4a1c84f715ee0c042f8943913fa173c2bd89af10161e6ca948a22959717c4a1c8acb144e0c042f8943909ee2bdc2ba84f70be250e457b856d168a0cdc4f94b458d5617c4a1c84f701522d646448b0d8c221fa42b283c90586543421b4acb8be250e427b857b15960c0457b4acb8cfe2b2a56dc14903192b2e27b85f1287215ec57b8b4504e62b2c1338feb161a3fca565cadb15960d5c13183611fb12d162f8943909ee02a45a28b4716b30d5ca134b458b9e15ec13185fd135e4b44a6d4af795ee42ac3bf947b20bd186610a93ba898f1c242f8943909ee0c342638619168a31145da857b06022bda5a2c5f1287213dc5a28b4986562fea5a2c2ff0af62bda30cc32b0cfe0c3424d8619176e15ec2e78b45135e202c3cd952917652bde5a4900e8c330bfc70882a4898f1c2433f8af70be250e42638c4516ba2ed42bd85cf06021adc9c689ae898f281441287a3098e2a8c17f869d0c320cdc9b78b6b15a2067c10a87ee898f2fec5a8857b098d2be6262900e95ef1c242f8943909ee0c345dc8a190602403c19b8b5918462be457b4bb989361af433f82ff140a3844807881d0c9e289c5acc57b1693405c586c4cb07b6546a57cd143042a53724a0c81d0c9f1a749be44c78b9e26ba03ec4c700fa29b2296c7f102a2054c29642a58d7e0a1434e932d140901f6152870900fa193c5a48b0d0d5625044a186c32a262be2586c32d1612351c5a4464f854a1c2403e8ca9161a30b43278b4986562f42327cca90b9e15ec33f8691051a2d24405864e96931e4c3cd8543245e1ada586c5cf0af619fc50288250f46193e4d78b7480fb1c2403e864f161a0cac50e4b0d8bd61a3c361908b15f30cb44f44af3851a045c18482bc8fd318442b1464f8e1201f42f5868f0c9e2be4196832b0fd22bcc56e4af986562ec23f4c49b0cfe0d0c17f832b1692098c2fe87e895e715b42ba854b0a9a0dec0d9946506562f52327c70900fa17ac347849b0cfe351c3274a9b8d7e0d0c142869d140a3884996464f8c9e0d1413185fd15361fa417f832d15e52a6e2b685750a9615341bd81b528ca0cb4586464f865a2b3203ec07d0e1219fc3278a9b06562f4a54dca9b0602287254dc5cf0af61adc41287a3135e0cac5a449af84c6533a327c49b0d220a343278a688fd31adc412881f10521e8c3ea871b0c3a18841ba859f0a3a134a327c67f0af6173c32786b705f20aec63282bc8c9f209440f87f30f7e150c258819f02120b0203ec49b0cfe01f4a6f832b0c9e2ec203ec49b0cfe30bc5bb8343050a1a7417f8a05041e098c412881f103a20a486e87d50f0a)))) (q (q (q (ReplayFast.packedGroup 6 0x2fb497b8c09217633cc152931d19c942ee85a856d0b0e4abc67c42a58a520a92844c3e30b61392e87d90c30ac9302611a815b1a021c1ca878c089c8314c4a5c4e338d8a42ea695c34d2941349e28090889917178c6454d198d124ba261fc5e7187d342e34491a2852f0a5ca4b4ceb8bb64b3a4cac6ff28fd208e27a81612266198c4ca882299bf1b1c88c4cd58cfa4dca666c56d0ae2158c6a44c5980d61662604c15b046a2fde1968b2097e72c24a878bd097bb196c9f04b978be61b523f4c6a90fd12e3e23f845c970706640ef4b338aea15c46044b2f8faa1fc2592ccb9240a34a2261c049008a130a58bc7950f36527a369c6d324d12c1e2f58c1e95370e3c54d4aebaa121b1427990ee95cf15c490b936b23891b4e2b886d2953711aca1749958b6e1b5a3c6c5cf0f0f15ec9cd938d0f0d0fe62fb857507f116a62d487d68f0f17ec237861a8e8b17dc30d46d3a44e47122d6d269273e51e22d4c5eb0d1e149e33f87950f36057a278c3890ada4822274cabd0aea2b0216bc49b0cfe52d416b43f9a746471218cc78d0e8a043a16bc727103e1ef40afd56f2389056e19787870cfe13140ad8e4b0b520a920adc15f0d7e0a1434e867f09e21e1c274954d103e0cac197832d15ce131417f8343103a1df416a81c505ae1b4c30686c30632056c37685a915350c663c3832f29e5056e2f4815a82bf1314197832b0f0e0bfc33f82c5061a2fdc70584990549056e3c286bf2912056c24c88150a5216b42938e450632140c25e814f1c66518c028837b250e33544d983f5242a41ba0adc11b0f0a265c4ca949915d6125c0af83f9029e13840ad43f987f213ba575c7bf096204b440b4ae79a16300c5998ceb102a14a42958d272ace34aa3c3c4f10da61bfc2f282ff058a1e1c36846d38cfe08d434e82850d7e553440e832f0da61c0c57343f9a2420fe408a810695cf131468f8e4b25f9056e0ad8319221e0824862481781d64bd2369c6d309e21794142869d2a9a2074195867f046a1afc27a942908363034294872709322fe2369c4f10bca0a1434e954d103e1efc196832b09d219fc11a86bf180a2cd4a1c8cb10da6126468646d3895a0fc41c492871a5113c633f869d050a1afc27887092a9a207419784c51c961c9c2d4c499153d14b62e98c5889e314b411a84e92a9a209c195832d0e32205c58385a909e213d485386d50da617cc3488adf15d62b74a688ae68b5316a404e84fb0a3e11bc5ef950f162d16a62d48b2e960f08d42748b8309ea553440f867f0d3a0a1435f8b07093213147208814960f08d417f83430a5a13a45c1832b065a205c1628b07162b1bb42629028960f50a495b848b098a2c1c97b830d17e62f742379006960f2c545938b2529a22c1a5c1c32b065a01f440b4b1b8bf611bca8c48178e0e2c6c27a914f0daa17cc3488af08a5b19fc34e82850d7e14b4384954d09d2207c1978817098a392c40a84991a163464288809c902f0cbc2968235159114b61a182ff0cfe1a7414286bf058a553440f881d065a13a4296881709ea13148098e4b061a1c9c34884990da217cc5914b1b966a543c6024817858a0a1434e82ff0686553440f852d09ea1e2603e87068a5b14b436987878d220c3489a452d8f0a19fc35f870700fa0fd428884e709d6125c0a79515102913a6aa6881f0faa0bfc33f869d050a52d4a6f85ab0a5908d627482350f1245c434e9343102e14145c345a9aa1e2ffa274c2350f1245c4280850519bd08d63c3867f046a1e248b884fb06a21a7487f85a30b520a14aa6881f054a1e1424b8319029e13d4274478796360fd411a84f5046a1e248b884fb06a21a7487f85a90db2453c33c878696371e248b883510d3a43fc3028505199908d6197878922e21a7411a9343172e142c5c74235865e2c6c33f878922e213ec1a8869d21fe168c2d482852a9a207c1528785092e0c640a784ef07ea08d23c3d5230f0d2c6e197869d0f124d0c5c14821a35643aa3c4c8410f365534aae956124ce210417f883f065a1e243ea879b0db2453c27a8b1b160a541c3258820aac32104673c79b0cf228123c4d55d0be620fc3ea869d2ac24bdca1c87890c9619f433f82ff2ae2328ca838ce6aae321043cd90b50ada1ad2ab0d55d0be620fc3ea87890cf2192c33f868124ce1b5c5e784f52a0e2f9a3c4c78910812d360e58b4caabb1b6418a82c506b61b643818351098a40baaa9c67f0d65553633f8a04aa8b306485755338c1e118232ac65523e1549e23a85d30c3d322e3058c8aa65f207c40e871520f64cba95fc60f257d54763bc83aaaa3714a42ec951a886f16f421b48178d3a19fc40b551b8d7e181c10785b0a9ab1a443695441855a12da847c6812881208634e86b2902f0a1435f8501093653523c3c351050a1afc18c8821211e1e1c2d18816a73719f49cd4c9988de11d464c4bcd88ea2f32a89c6050a0e4242928c60b24a1543e2f99296aa0f14048f84b7f85fa1aca11ac60716fd08b611682350b952dfe3028b7e8cb3182c2b3452f9d5a09021f8c529071e1962143c52f050e1c9a051c0a307e210d2a4fc67f293d52161f784f3290913c62f884f10da9540e10a8270aa031bb40b088308b3b126c2ce54e98416097c11554c7a1be49a28a0c51107ea53a46884fc98bd218fa2ced4c70b3a168c7e490eaa1df450487754fd8c22) (ReplayFast.packedGroup 6 0x96414f8679151e49a454e832f0e752e2693488350f2a126cab4473b89fa51ac0c4873a88bb01b49b040a788fe0fac30791df08ba029c1e48c3e896b126c1c784b4965b0e3c9c08d1895fb2a3c57e8b2d0a0a2a725b6c56f15752cb63488ac504b22afc2e7906d15fa2afc2fc882f20f61b8436d86a1165920a62e7838f105248e259bc32f14ad2cb61a68b8c9617173c1c783e321ea11d48734afd958e2bf453f8a8f04b221a42eb8691053e19e432d870922ce344427d8a9d155241b4a358189065e1cea57ec25910d2175c55f85fb08de49a441b87a30c3e098c5094ad38cc249f2534c49b27552676279922690d31a44562483da20e47f2414d10b2a611c362b787448d97126c27f93aa8b430ebc91e43198a221b2a12cc69315661a4c544869325b60c6412c85d120da20bc83d914b0b422e2212cc5a106321a5c96d911904b21a4c32f8b9d0c161c3491c833b17262ddc5699103065e2db2386c67906321a5c96d88350f361acc417907b0b421a4c386850517111c3634b925306d21b7a2d0d2db0632181c34b870d21fe20fc38a906d0ba217342d08679108a1c6442190dd265e1acc8e282590ada1a4c32d8ab1239611a441e470d869a0c62365c3f509dd0e4e1e782010b310dd62e8906c86331a4c96d837525b60c64417906d0b9a0cec91c865b04b220a430895490d2621a45348c2313e50c66349831909f60e4c27e8a9687274dcc83e4319a27e4b6c41486930cf21c3418c916b0a421f943cd8a0506763114a9d8b2c86334b6c349829f0cf22a8c24d920d0d964b2487a84d30fc620d41f3851f0f2a12b425883c301da04cc18c83928e1b4b6c32d825910521844349899d26de20d4386499d8d262a5a386d23906761c324cdd1ed036e51ca493cfc721c248e2414c693156d0dd61978a5484b309643498ab725ea1a4c96d8259105219e41ba832f0d324464492892719020d348d3932f0676318c3598afd05f20dbca4284fb24a50dd634992db25ea09644148699223219e49178841107e1e6c38a86b3247241b419d85cd0e1a0dd44ce899b19522cb41b78c232a26183c667470d8cc6198438648298cc634e434b9119065e0cec6908a5726b62cda38dc4fb27711c369ad927d16150dd669092e91a45096697a92db0d261a4433c865b19a61c24306936b065e0dd412c920d103e0dbc35994c90d32343a12cc1890316126c96d86930d220a7c33c865b09f613fc920934306825534412881f21ba1efc38a9283096241b407685a10b360dc4087870d04b10dd6384860d22d613ec920834106764d0caa682ff104a207c41388290ffa1c5438c871b247214941ba931d08d2096c320856d23a62aba9a1d34314a94dae96d832f26d641f29b9c6630cc2058489985c909dd4dae669869314aa21a443595011b694d0e9de8a3ea0fb1a4c5514cd38d26196c669907d1546196c96d86930cf23444262906114f213cc9258a68a0fb13ec898809d1561334e96d8693053e196c83e8cd3065e4d0a669c4fb09fe02748b38cd2a6874b6c349829f0cf245ac0c4873b20da1744558507d8cf2196c306913109f648348b587e3103e062428f8469065e1cec83685cd06de52a431e473b893620d44178795227e12c4964907d01da043c04091cd0e751e663a0879907254c762f385e916154bf6aa6834b265d4bd63498a0ca5d31a642e8857527494b6e349869115694b3ea77916ea55f035405a518d8c0a143436d4cf187ca4632205c40b19e135062ba856f1a81498687a93851a31494e342869724c148ae30a845c8a5b098c296522787ea1444273483b90764b6c36f87db0ca2541a90ac7e30fc21f5483d95070ca21b7a8ddd44529ed441e8838a10a357022c0b351a386021a04358518d8c0a48ea8b8c46b0a06147a8a5c5050d42200a890c3e9002544662809252a1f709fc3468814a1df140488d50c38c8219142f28702a17707dc696c19903ad1d9e0f1918c8e6b1d2c3b3873499b301e40584be581ae50c49e880b88ec7063c3b14b998efa2fb2592c36b20012be6381863e936f126c2564957906a1e6caa6477d858a0c3417f877d0e0644d23bec2a512ae1df45e588f311ea3244602849b2a9a311c4128389071e1ff460690a7241215b4a348c1323a62d523bec9572a9a207c3ea88250fe60a944db942909ea1df4643920518fd1df615282c5061a255c57c87070d3a09fcaa6881f104a1fcc4db83370bca1a3c60f8531103a1df41ff86c10cfe2c9424d8c672a2e537c623814f07123e5490494ab28d2085491089cd21763362592d42909ea1a3c59a922b058a2e648f6834924a246ec0e58d2c936f1efc33f8be50faa0ffc64789b7137232445928d1297cb0e3ca208d1895f3553440f827f0cfe0bfc152869d058a406470b8337296a13d459a8c8725ae198c6794957858a0c345f2827f0cfe0bfc152869d2a9a207c57c8c6d12ae256c6488cb1296a382e2628e0a95f30bfc27b8af897cb0a945e58bdb11e623d464885f123f213dc602870709365534623881f07121f546128be507d611fc2174c91904613d4648401380261d5c0aa50bb853a4afa679c35f24e5302623f860f2295142624f850923c92fdea4e91ab24d10a9619782a50cfa0bfc1a18235050a056c34e9319170a33cc60490bb17ed0a9611a815b170a340417f8343050a1a74196832b1642)) (q (ReplayFast.packedGroup 6 0xe3c6234acb933a49f4637478d8d222aac32d849d0f1a155439f850d1752293412c86930d2241f46558611188a20d49b784fb19ce29da3c6caa50a1a2ea412c86910da62aaa39fc2590a1a2ea4526873f053e19e424c869b0a06311441a89570f2a1f343cd84b125421acc09a8aca8e7f10ec2868ba9149a096434986910cf2198432d8cc10f1a13142818aab157a53c43f291710e7e179c1f793b924e213cc903851f1d7a11a4220842f079240fa3c6c2590a1a293434d86910f1a2b0239fc69110ca32fa300c60120f1014e39f871100a6043a674c36f1ee93336040801298df255c6374cab90ca32aa5d3c70924b92e3e1f58b8e949b333412c8ba7149a28ea632ca5302b628f23b3c0470ecd29363488a9f093a29346328a68949b293454a4a69865e29422bfc38d0afe1502526cba9093a143412c86910cb629a427d84ff149a15f47128cdb95021b4c53d4a4d893a29a427d84ff0d220d5c5268a9e971315c455e4a4d9752143424e82590d261a4433c865b0da62e2466d8ce7065e2932673cce722cd336e4328a6a94d32ea428682590d220a7c33c8a9f0bae49a45348cdb1069339e053870899b7126c3ca84ad071a12c43cd87ad0bae49a48b5920d105e04cc3f18809227e147c96484d3019e03b42d3810f0e821e8423d857b0c3a0dcc35b4ccd8d222a7a5d4cce9065e2ea45274cc18d360e9c3008d2699270c7c9df4ba98d222a4424e8c9318ca2ea2649ca870d222a4424e873b04b249a4417913f17524bac0a784d5093e2a125d4ca3904b22e9e286926919ce20d239dc4fd1509127639d8691174e340428682590bae127433c93a719c9156e301855a974f1cec3488ac904b23114286849d106a1e6ca94873b15411b4e34c86d294ff342c3f98825238a194490149cb832a087240bc7030c85127628682590af61cec40b8f0f093a331467e907d1a35205e40b8f0f093a0964286873b14fe2194934882f227e272c1f187f119c929fe2b88cc119f2272e24d92392ad620d240bc49d04b23c3c28685710e76205c6608cf920fa345a40bc73b0d22205c67687031e1e1cec349865b0c1615b42b183c9235e096433184c5207614fc7cc90cb26b629fa40bc6930cb6182c2b685630792127443282591e1e175c286829f0cf20e3c836907d106a1e543cd942d1396205a5b4c5c9085d272e34887028df3179c32f865d08fe50ec61f86410332021c117821c893b127412c8f0f0bae1ae428685710af61cec294865b13962ae467e8d2f188a20dc41a882f0f9a44fc37c8ccd07424cc468d49cb8ada127412c8f0f0bae1cec34886790e0630244e54a7f865e31da4e5cb6915251be63098cdb17520f94a8886f922b6053c6499487167d16060fb827889cf01b486493c2893b19849dc82591e1e175c28685710e76139c67c906d10721c6441a879b0f2a439c2bd8d490bce271c4e583ef0b0215fc14f867909f6147c23480cf14fe137c2178389285a12b425b8137093a2e9a873c50d04b21cec2b884e719f23c3c2eb866120da20e438c871b0a41139e39d850d04b215ec32d856d09ce158c3058f0f0cc249f41978c9289cf143412c857b0e76139c56150e18d364282273c69307920fbc2f3920f0cc213cc23f83ef0a36139a787c73b0d222b225b4caad0d962a0a432c86515360cbc52548658d2229c439d8a7310ca0d5c5b44cd38ada0e843f44b698a1a096433c9269106a1e6c5028a3492af255c934486594c60964286865b0c2215f427d9269106a4dbc532473b8e761a444328505153d2196432873b09f64dcc2868cd30d2e0964622882f20f648bc787832f16d13c3e282873a901b15c44064d218c261a4c330865b075e0e1c9bf8562902f0e3c25b903b026a4f4c40b8f0e95ab21043cd91c490cb1cec2808691155619e412c8865154a175c56a912c90cb19e412c850d19a63484553833b13e217a443288670d2e182c505922f107e0cbc38a8a532472308c533507d871e48e4926946e9a4f15c49c84d218bae15ec93485f90d2e20dc41a882f0f461e6c83d861d0d620d9c9ec4cd38a1a1a5c12c8cd319d31a445484cd3940e531c9174ccf83d65272631d13f24a91246612849123192bf61a38b6695ab0d345054a9b8d2229c2434c1c521ed20ee36d8607140d1ca634b91c326224e6a0e8c72903a11cee39d8259298e20ec3cd850d0d2e19e436f922f140e1a5c32392529077096441a92688e77143434b86910e7621049178a148e7714343488a910d2e096432d879b238a4e6c2b88ac1157a182c9b78a9e8a1b21a439d86790676318c56a850d1662349c594450d90d21cec57e865f0cba499410a8341153633a4280850d107650ec6534a9b8e762a6c2868aa8953721a412c85d720da20bc89f88370f561fcc10a8afd0bd2197c32e860f2876430454d83df23de32ba56ac8690e7609642eb866326b636d49b98b1f15aa0d0427d906d0c0e437c3704c6390d20cbc39d82590bae31d4836882f20f62dc491786a118f91cee39d8ac6988b175c8364a7f8cc249c2286c86904b2175c33c850d14fe29a4547450d8a1a29fa54dc5e9290e43040a783df29811cee434832f1536296c39d8aa902c2198462283f514fd3116277851114fd2b4e28883f502c213ba54dca8f14b6096443485d724d220dc3d58a9b0e7629bc5698aa88df3083c37c473b90d2) (ReplayFast.packedGroup 6 0x14c459c8af91b9a41161138d5a95f300142988b390452088c6af4399902e1c042dd85310b6a14cc036806b0b2a2be487f86410912038c55b85310a6a01b41cc8537000a01ac0de8d4d06e2411287fc06d0a6614c40358537102e00140de85c10b6a037407290ff1e1e4fc49e19049080e14fc881c2291ac9101e6ea8d5b080e374287fc531156d38061968c8e95f301b4299853100d616546c38e48902f1c0c40b8af91ca9205e70087010a6214cc103859507b6205c873cd9d1c99205e1038ebd102d432e1958c94a1930ce41978bca902f16ec2da8816a0f316ec2e086730b6a2f2c47a943715e141566ac8db3044a36ba70cc0d5215d380682a8e190e06380270cd05515f21c0470c8dc70c6e372270cc36f1c2a18dc70c50558a6614dc82a93e320aa038469986650b7617042e186730b6a0bbc83c835d04e2506ca1b50798b8619cc0328d5306b907ee0fd81d8a0ab1c0c38086650b7619cc2da864301c6415417990598276063282ac5bb0a6216d429986430c7e0f640fd8594a08b373429f8df89b9714c429b803d03fa46240de4d459b9614fc6f34d398a6614dc9f14af98ada1c0457c8d390e06393269cc531208a1c042b68d391d92351409f905920f246141379054a0f316ec2da83d70e0618f282cc5310e0209b482ac33b1671411669c8d331a8a411482c90550ce614c4299865f05760ce460950558a6641542dd85c10ce614c42da853703fa06f4197943714ad41662b88ac6a08b41143805055939215c44eb5049aada3322822c56d15f316d42dd8af89e1f2d042b88b3a9a7315b42da87010b762be46a287031a7214cc78787010ada16d42dd863d01ca080c380856d0b6a16ec31e86730a6214cc32f833918260c24968807507ae393269cc7010ada16d42dd87030c7a080c29885330a6e34e43358e390ab207646f9466b8cca19cc33585330cbe3e661e591e89e1f27342b889d899f333e42b88cfe9aa750d48994d458a6214cc6a28d4f0ae2354a764c5330a6e4f8c9a04d4da7fa36ba410c2ab1bad150641085408e031c1c29885330b1e1c046a68e549d8b05e42174d4d8a6635326abd3eb1b8d35366ab857b0ade35326abc5310a6653146a14d499aae36dc1b68db28e0b07f40de47018e0a305c2988d3f0a6635242da8abf0ae21c04720c707252d1c167208705000a0cdc59f4e418a6214cc2c785311a7e14cc7628d488e031c047204d3581fa34d2762cabf0ae2395275ec3d914d5304e60d8c0d0ae2304a712c5b90b7e18fa708c0e1230d36261eb91809a5f097413388ba9a4f1a5c280867f18c64eca690d0551d8a11048224d1b9d76111c81e4ced8cf64ba2673d059209211047644b8987ea2e2266dc61507d6119a66bc60f00a2012c1f5915499831a648924cbf8c221aa4aa44cab8c1e16dc228863c993f183c1fa86c528c21902573c69915cd03d607a92b2993729141aa8a129917058484343f18d120fc2637c707172d31aea8e8056975317cc10a92ff0dad2e2630a8466902744ac8888812959715b441944ef8d8a557c2774a9b8cce138c37a441589364962207c4150b3e103a535c5330a621652526c56b0aca0e04a3a499d81de47b40eb81f90575219610081bc8f1b182c29985e329ba322a39fc2bb03f24c9238dc0ef05820af40ff928e8417082c12e87728df3021401646938c2e1c1a348c0ef007a00ec15f465d81de4d5c08a9339213118060778065007a00ec03194ae8aff0e4c2b5450da19615ac1c9856489cf1474812446588ea174c50842898bc62c5a12cc5ef1b1103be33c82590a1a29345d4869b09321c6c35e82890bae49a49548837106a20bc3f987950f9a1e6c89f857f095a12c435986af2ab20e2c07781350ae213f4164c4bf229a0eac164846502390a2628682590d220a24273857b1581139e144850d149a1a6c12c86910cf21abc41287a31582173c4d78a14893b056c523428985122ea438d850d093a1cfc12c8a4d09fa490c54d865f0cba196c348869b053e19e43068601150211fc2f386930f1a1abc2b685710c822af4a1987e90aca1bb41e4847f0bce1274306864109ce1be49328e108f1b13f424c869b103e20743df87bb0962131c8a6428997521c6c52684fd0d7a143424c869b04b214a433c815b188e281401b838b103e20743ea94b50f760a1c26a84d30512130c890460189fa126461286010fae4dbc55e473f893a183438d850d149a1a4433c865f0cb644c48d884d10d36131428a906109f2179c60491d707d611fc2b693210d5e118440e83a10f764cc238dc73f0f1a2ea45268499093a096434886790cc2196c565871b133a185428883f509de29acaa488651a4241f4901856d0aca21ec52381d527b529ae2868ba9149a126412c86910cf229ac54d8b89240529ae34d85d720fa43ac41a879b0d5e15c4535499d8e3614345d48a4d0d3609643488679133a31ac83e86d3193531ae66b8c9f0ae24e4c90b499d9752293412c869110ca41f4540471b8a1a2ea4526849d04b21a44330865b133a31ac5408611188a20d438d936e98d714345d4849d0cc21a444ce8cdb04b12b2e2868ba9093a09643488661159631ac4ce8cda98d72b2c2868ba902b609643488cdb093a1444526850d0d362ea412c869126e6295c3698ae718d52b2e2868ba902b6293424c849d04b21a443308acb10ca))) (q (q (ReplayFast.packedGroup 6 0x14dc01e93e5037a4c2c14f821f1aca4674a0b812d1b5634d46cf4245839a1d6c0e78de71ba209143a4cd650b2708a4a0f4245848a2be222dce290a6214dc06880c50196033c6fc8d751aca36ec9858af91ba2091610f941e839f07e489141cd8e92073462e8a7e839b00cc6f38047039a073c6cf812d1732091438f845b0b2638a222dc45b07ae38aa2c9c0d1019e37e48c98dba88b7489471542458a6614d41dd8245182638bc1e083cd876a389a122c5310a6609121dcc0bf19b1073e0e78e1d039a170c7158d8f06b2555c1864245856e238a0e7c1cd039e37e41b595451b75073e10181cd260638aa0e6cde70eca19942dd85310a6e0b1462d82df039e1bf471882451c5e07a41dc81cd031e37440ff81bd000a1c0a1dcce1d0cca16ec37e834d06b509162988533056e0f6c71541cf85be387416287650a6214cc0e781331b7638ac1228ded1c4e00841dc8e2f07b60ada1dcc3cd255e35d20e7c2df1c3a0b143b280330a6214dc2c98b99185238bc60d8c55039e063c6e8803d27ca07fc0de9265077235d406180bf1b010ee602685330a6a34d46d5831714ae1564713845b0771073e7f481cf1aea156405c845b1c4d30a62c982df1c3a04f402682c5008e1d941038d9b1ba2063c7f481cd1aea092c05a8df9002a020c8d28d65077630a438f4d9b840e14c429b803d00ea3af41dd8e290e3e032c0688d819aca4c2c6fc4b9983ca07a46fc8b991c5d164e09e804d0a6214cc0368d8103c607940f48dd11bf238bc6e585929b0302f403680470a6214cc38f8c1b056e38ba62dc2c50e92316a62ec2e3058a316e3cb8d9e98ab011c0f4871e98a338ac0a4916e9853032c05f8e291aea012c6c04c1b87760f0460ad3051c4d2eb6339865f057a30525ccc5310a6636747184b3b9aea50746b24b03827645ba57cc5c10b6a3b1499a4a178266043a40bca7f03b63814203c3731bf10e662b8856f157d0d6e1cc835b0692285a1ccc39914910d6e203839906b6243c48885b50cbe1b445818c5c880f2cec1cc835b122214c420386730a6e197c57c8c5d000a219415d881695f315b41cc853318aa14c4628868317ee067c57c825b0c6e315c2fb910896770e64299835b18aa14c46288b3b0ae2316a59dc39906b62cec62e8005080e38541cc835b122219cc32f881706da37cc15d4b3b87320d6c487891116070cbc2658c2895f30e6420385c30ce616d432f823d05762bec19e8bbc83b714cc29b81f703b527265cc8c1a86b7101c298835b1392006c02d91db11ea046467749c986b6205e40b8005139223cc578832d09962f2a4e4c337065622842658b02902f205c4ed8c1d0656132c64a481786722be2348cd9b1b4e15646d0435b86b6230c339835b0b861a448998817065e2dca40bc4070ce6197c15e82bb0b6a205c00286d721fe05dc6a4481786b62eb2348c65f080e19cc15e85b50d2205c436b8bac8d23101c3398691065e50d45b9435b873214cc29b81df102e0d6c6f281cb1bba0cbc1968d4f000a2cea40bc5c30ce644cc29985370732077c40b835f1bc9205e1cc8533102e072c4e494349be743fc6ff4ddd94ae072c5b94cf999f236f26b6ce49078e38ea6a9c5310a6a4fba67ccdb10ab2371a606cc0d1ca932e62eb8683246649a253fc5330a6e4f3a203ca7f080e393257cc8f306760cbc83c4407873219cc29885370cbe0c3438180052676101c3818399061a16d432f86d702860ad40bd94d319f22be253fc14b073229fa606cdf30ab238e2203c399080e2ce60a58a7fa8160c42203c4071c91205e48889cd0396230a380cd4d1b8d132e2e186731aa5101e2998399040e14c498985948733205c2da865f0da22ce41cc8cb9080e0f6c265806f14d5101e29a8399167232e429887010c6a4f3440b80050a6e21942e186731c8613dc60681712266380453f8d5702f6101a6abcb21065a31da53fcb13065a31b2203c689071e29fc2038df904462d02606c6730a62197c160931927fe33bc6068c1b17da29fc5ed4cb98b7616d438086411c920f5c267814b0292355a59cc399102e001438085310cbe43fc65c86371ada2d0459c8b210cfa29fc9338b129adb37742988d6d1c12350c0d28c1a9c1314c47048c0d060239243bf8e149c1306947044d6d9bba19cc2da865f08360b04114817b1ad9382633e865f17da29fc9338bda89930f6c2644dd98d1229fa65cc5b5102e197c3684c13840e3af2264c20514d50e6640b8dd9073213242628e428993001487f85c30ce614c4299865f02e605ec89982c11826380419b8f0e8733205c6ec87010b6a197c1cc863b0da10e6640b85310a6a0e641ce85c10b6a13221ccc5c10a6216d429984330732412465c4399902e00146ec83991c1209c2700ce011671382640b80051bb243fc1018ec91c1219cc29885330cbe0aec60990db282943fe29885370e09376640b90ff222233e42998817000a3c3c29885b50a6e106c6ec4cf98a66001478785310a6a13dc8248cf9073a0e3c6fc82271ac944462da88170cbe16ec2b687010c8243fc88886d69bb3304c0e081a51bb1444629885330a6a109c824817919f20e741c7910b9bf2441e1b88dbaa1ff205c00285c30ce614c459c910721fe442c0b991331c01442e40b85b50cbe1b5a883c531102e0e640028537037a01bc0ff818d1a9143fe40b8af9800a) (ReplayFast.packedGroup 6 0x43c3a181aa829319c43398107028a03240a4817903b603142558e3c83b705e40748d7a828b03240a281791c8505160c58dc081d300e429b853501d1032617180c9028a37f40ed8145031602f48578dc083b70f340a283d51d92076c0f0866b076643fc002842b88b639321eacec903b6368c70682cf1bdd0ece00385310a66375c99183b31c910f360a282e3019638ea0a2c2e3019605140c58dbf029203248b78dfa876714fc6254145a6ca0512122c007071214fc6a293e9059e36620a2c3d705c6032405f818b017a35bc6d9814508ae124c31d8dc8828b09140c581e11a7233e46e38dbd0096365c1eb80bd000e0e2429885331b8a12f4687898d1a9a45fc0fe8bad028a3622171c18b1ab202f456d8d6884d7013c0ed917f1d91091622a81ed8a6614d41d941e187b20b8a04fc7690239022e2988533011500461e090d8800f001ca36800707aa14cc29b801103c239240f481d91bdd026e298853703e24c2c0f64011800e14c41e4809b05f210ac2bc8d69079a001c7218d531c76033c6b6826b048a0ffc9f8809f1b5a00442c2409f800e390c6a98d6d085635a404d82f90af209ac12283ff079a38ec06785310a6e01cc0b88d950e3e1cb404f821f037a08a46eb4579806600d401886f91aa909ae2c9826b27f510ae0038e430a6214d4a06409b800e390c04d85310a6a0e742158d6881370f342bc80071c86354c6b685311c921d246c88e0d01360f2471a409b83e60f340638031000e01248db872f00621c7c39e85310a6e14d49f8839d00e60ffc04d90f10012087c08781bd10411d261e680c7006215e40038e430a6214d41ce83c907fe05c46d6807b01361cbc3a491b71c691d260f98e0c8e57081c5e446f99ab6501c6b04639825e368a2c9c049008e37a2122c245000d15e609b8e0c8a83078489181ec88b718ec38444078a6637c420383990af6303a1e6c3cd000e51b46e0442f840e433a203c533182237c21e6c00708ba4fc2171c5310a6618e48f5426b85c629fa122c5310a6a0e72112c6ed0a3107be34185d70a8107ae7238e35097a368a0e6c13b25bd069e9a38098801f017402f8a6a800f001c6c581391b3e38b40038d8b02e205dc6d5800f1b7503a602592b4801f04bc07880071b1605ec6b2807b001e5064397872b0e961d743a8811d02aa0b14195836f102e38146f39407261e3742045c6350b1d020e0a284aa801f087c11482271ba243fc6fc4007800e020c702810903de07ac6fc8bad1ba1001e0458e290106381409a80071b3e03ac0e6810f0e82003c3af80d108b637e46f38ec903b5003e0228e290106381409a80330a6614d43a090d907760efc1e64007811638a40418e05026a00cc0268245080e1d0421780071aea010c38f875b044a37441558df5021e36ac074800f034e440c29b853500721be2112c08b1c5210bc1228083000e35d408486730cbe0af40418109175a37e40218e05026a00cc298853705864fd40e08de71c5e087c1354007880e1d0402680831c0a04d40038dd1007a34d46d580ed0552043a003c4070e8215e46fc808b1c5210bc122804d0106381409a8033055637d40878dab000e003c69a871f00721d6c6b28225034d15e60418e0502122eb46e88df5289a36aa217c0bd018a032c59d4407811638a43af840701a2116c6fc8d391bcd101e0458e29048a020c7028135006643640238de7080e01cc89144078066022c71482450106381409a90d900923052122c3bb077e3052045c0831c0a09146dd8407011636ac07680831c0a04d40e6810f0e821d7c0848bad1ba214cc29b8e310c764f8c1398de7043e4c3a122cc511bf2020c1b68e04839f01ec0648098839b020c1548e048117022c2178dba811715e4041c083221610bc0e74083839e073439e85310a6e020c6b28039010a4c2c6e882ad02d636ec099810f01d203ac887804d1b3d020e04181cd0e5a1d240458d7500f2091404c408b8e92164c0e781cd0e7a012c3b2808b142e36ec099919d021e087c07491b3221d285e339865f028e42c48ab4749818e4cdc6dd4593853e455c0a58e2a848b087c2c941cf942e1d246dd81cd0e5a36ac0e78d65048a37e4076873d15f2043a50bc1cd0e5a36ac0e78d65048a285c6fc4af980aa505c10f8e10848b03241229416942f1d246dd829f028e455a3a4cdab039e359404181cd0e5a506410f82451bf2164e10180e504f618ec71841cf9b561d240e78df9142e03b40e6873d0b25285e0a3808301be00e40e6875b025a38ac6cf83d7217a465c6f381ff1ba2088ca0f41cf810600e407681cd0e7a080c0e7810f025a38ac6cf83d7232d073e29b85312616073a3a4cdab01da073439e8dbb0266164e087829f27ca073e1568dd08107020c6fc9107010637e40e6875b039e379c22d872d0b2635940bc8e2c8b270914a0b8dab085f05b471642458a6214dc10f822526723742041c1cd0eb6073c6f3845b0e5a020c6ba82451aca01e404c821f21fe164c6e842458a6e14c49858dd1039e379c0e6875b0e7a0ab4a0f821f048a02146d580ed021e04cc7088dba848b17042da94eb085e05cc0bc8dab1b7603b450b4083839a1d6c0e78de708b61cf402587651ba209146dd81330e9200e4041910f01d20ab40874749839e379c0e6875b08b61d943a48dd091c7035c8c347658096080c0e6872d0a62)) (q (ReplayFast.packedGroup 6 0xc4c03081ab04f200bc195826b060b1c247ea426b8c2a21440d5802f0602164c496870925b106ae0d5802f11de1da40d5802f11de0cec36e888883b70ce44ed41ab867221ec017c02f00ca19ac031831306b61d242ce402f8d820184032826b04f217940d591b3000a18341ad90cd00c6019c267866b0626087c0ed803b007200bc01f88db11d6211c468857920763bac7458ec306060c141c680bf281d09ae13583cd1a5e0d6c01c803d1cfa08a47c543cd807200f411d835b0356076c360806300c200ec00a801700ca019c2f2860d0c860d544ca86d51d7a165492e88190b96087418f818d02f909ae01c803d04760d6c03180650cd62274189826b11110d6e0d581db0d92018c0308039007a019403386ff0cd6166413c831304760d6c44e8751110a222444d830104c615ec7e9435b8cd60d6c19b88ea86b701940d5806703b61bfc2cc806104f219ac697835b066e1d0a1adc039007a3e241148e7a835702b40d588a1066e19ac47941ab815a06ac1ad8061007200f403285f32a12543413c8629218219ac499832b11e506ae056806300ca275c0d588f3062609ae180859c835702b40d5826a86ab1794306863e85c70f943bb8c24815b153c17180ad0cd61732056c2e300c2019405682790aa200f488a889b066e19ac47342e38a9e018403280ad04f215440ed835505c600f469583cd07aa445444a83370b090f361aa854f1a5615440ed82e3046a0cac1e681ab11b5153e2a8806100ca02b413c803d100624b488a889d066e153a401c32b0a9d173634b855103b602b41aa803b007226b449488e70a5219f41a9828120e220fc3c2919b12fe053ca5a818309ea268a2a8c2e3015a273c1aa826305c6274c2e69509113e1a5c17180ad139e0d543038d2b066e48bc4d988ef108603bc3d185508b9b02b4030806504f1154601e803f183e15442e694a28ecb03bc84c4749807600f415382a91db5167601d803d1f1a0ab477045858cd6236a056c0ad0cd621422a7c66b11d502b619b835505c6153c2f2866b015a1614a0d8215125a232434b8301245e21043cd891d299224622c2c3550cd6222444e8697245e21043cd907e815b19ac056832b111102b617183550a9e1794a0d85bf2a12096c01c803d2a1a00141a9866b03b6181c01f832b11b623ac34b922f1086210486e87cd262a02b42c286370c7610cc465951b07c60f8446b88cd193e118c46883a109f6428446a4585aa12096c1aa83530c0e0b8c2a7866b065623ac34b922f1086437487b81c5046a23140319157062a179436c86d10cb6198c1ae82ee8a9f227c2f4941b0cd60854477832b12610d5633582e3117e22941aa88bb0bca153ca0d8215065622aa2a9c38f20750d5645283550a9f0cdc442435580c2019430b82792a110b8e1aa81ab05c60cf442842e38a9e185c17185530b0a0ce4444455386aa16740d585532332223a2a9c2e30aa6153c2fc85f50ba200e401e803f0476543412d843308d24ca4876459d86aa06ac3a4435585c6154c3b2859d10060cd41aa88f690071d9419788aa8b3b1d941718553007e200c45888ab114e221414286a306a216749ae88b490071d94401832f11ed200e171855306a91d9617185530a9e185c2c2876506760d5444645538cf21a14341855312f10d562a7835524d51d962a7861705c6161419d88848b0b018401c803d00ca17d410a8279047d0b8e2a785f90eca174401e803f108620fc3d1871506ea24e423a91fd0b0a186c33c82e28ecb153c8a588b30a9e452c2e88971127e1a1423a883c8c031a84300454f8eca200c2a7833b1125200e01d803d100603bc84c854f065e2462401c32f0bd2506c10a833911911d962a7897e8c03141436d454f8c021a143b288a7069a242434b9071108220fc3cd871524d2153a3b2c76503560ce43b4c32f11911d960d58765069a1da4417907b20e21a5c35089908ed300e401e923906760ce44658889042a4f123b2c33911491b762f491be8c031a8c342860125fa22f2300c765065e1da436e883f0e2a48e4162833b10062224300888e9007200c33588ca900700fc9ae47698dba20fc38a92390d4600fc19e876912a24d7444e476990821e6c3428b7e8ecb1d943b4833911ad1da61a586a30d0a167413f88508ecb1a8c34280ef065e0d2c3b289210b3a09f4968476581de46f23aec8030eb7437c8764751913e076c44a4553807a00fc2f685528c3b17e430e474f8bf2444a2c2c68323f9153e01e803f1202241c2f1854f0e9e15b42c286b08e930cf419a88c88e87236c2bd88e68c030a3c30046518ca2200a37cc2271f0d19ae0d5948e8b27161447582fb1211161617f8301118915e603180670957133c8094457826e3b7a22ac301201d0f5e1d3904287ab24940ed8930879b24040ed890a87671a642ba91c485c715b42a88978853319ec9d3426b93ae243c30082a5051e24ca0f6c6892405076e3478b06835703bc14692d082eb013c02686750cce0bda0abcfe10e8637d20a4c0c502ad051614c810681d313ec04e40c98bb24e0a02ac18b019201546cb81791b4902f622981ec80ab03240c5805502ea05ec6e140558192062c02a816b02e6370a02ac145019200e40c58055017a001c1c486710ce614c429b810701d205246bf8d6f01d603140618dbf1b660f5c98581e104d636bc3808db1055a) (q (ReplayFast.packedGroup 6 0xabe19a89c3055e267c27a884b117e295c214832d112d103e19a89c3055e267c42588bf08250abe20788e1055e104e1958a56881f0abc52b83351386212c01880372a421db44a483e30c9626a426c840f082611d42f089bb112e1bdc8bc828d138e26fc11a890289b313644bd464b866a270ca908949006200d43af42af866a270c3d785f312f60abca9084290f4a252432585d913510abe19a89c30f5e08540188037006623841578949015213dc9ee8e5f1d02378499f42af8f5e25ec24d868d2a721f1c3bd87bd227e085401a80331f8e053c899827d137e0c0415747af866a270c0188037112e1ebc470897b09361a34a9c87c30fe61eac84689a90d1e499c4a483e30bc2104a3d7c897066a270ca9089490bc225ec3d2c335138600c401b952112920f8c20984d98f521e5426c867f137d1db619a89c32a4225240188035214e26a43afc81912f5192e14792c289b3126ca9c43358c96212c01a8037066a252465c89a911560ce44704335866a25942ee84d90f5620dc836897a89b300c401b94ec866b0cd44dd860f006e001c26c899f12f60cec44b875f129244a459b475f8d0a126ca9c87c30f5600c401b85dd25c513663258335137600dc0039139166d0cd619a894912f648e441b87ab066a2524018803708ea103a19ac61709b2295c4668335112e0ccc3af88e089b3136441b88d121d9136646887a30eda174445b85fd0f4a225c95385d10c3e11a44bd84d924fe267a26cc49b2a72493426c47a5806200d4a7444d9806e00d465c89a909b2252430b88cd14ae43b434388e12292192e19d889689b3185c4668a570ba200c401a803707c6104c3d287af0f5644fc3b7883723fa192c34384d911c2053c14794872266225c104822b04be22da466c8cd13752346342897a919b17440188037119a25241f184130f5620dc91c897a919b212c01a803706660cd44708897115632e44d4475f933e54fc59b44cba83e0ab43af8741023d005600a84ca91970054a5648c9802a4a02462c015192522fe00a8c90917b005495f4831802a20c245dc015191122d600a8c2282cb00540b248b3802a465a458c015223922ae00a93c6914f00548ba4327802a0c9a452c01527b5228600a93ae913f0054958489d802a4e7244dc0152679225600a8cde812b005404a4893802a445a402c0151009223e00a912e911b00548374889802a42f2442c015216d00b600a802c80eb005403a48838c1a0d7a049c09307f919be00a866f053a0a6c10a92be8cdb19c4333866d0cc23bc243dc61103b121be6b186d0907b04c408e40538066014a20ac5dd10790f3635e8414828f051c1e64767806a1d9a32ec0270cb9214628092148d971a1436546dd8b8e1b7235cc5cf0d71058e04881628293010c0a448478b7a2932410c67f24ed12d634484b490331764596481781de42c208fc12d023d200e07688dc86ab1bfc1aa47ff8a222e223cfc0ef15e51e3e07792888f0f03bc937477781de4d5a3b4c0ef26f10aee07782ba858303bc16042bd81de0af22a3c0ef0a8d1d460778cd48e931a044a0474381de53621fcc69907f117b62f68aea8e731af48cf46f78bc6558a36ec5b924691ae62fb91588cd703bc98f464f8c1e50ca2e6c67d26d917162f191fe8b3b1a0432745939ec654b22c2c5c10b8915e6077938e823f03ac087400d825a03ac25e800d023d1546a7a832f0676279a232c2f705de0404a52444980960144224845f1106145c431805100960fd4230860f10e2452c421883f0e2a213c3d1846510b2153c2a8887f24fe1e3c20d884d10ae0cc4429455186ea21822a7c5b30b6e1182224c449110512de1c790348893216c283851b089112be1a6884e891f17ac20d446d826e1aca225c05b00b20632224c051009634821f2d0f5270a342a1eac8350f2a49da0b1c0150432058a0abc18f02ad0afe07782be879b50040c643a981de436a16dc13d1b520b6c093435b8b1a47220e7c227039d0c1628384ff1559003639c879f016600341d442fd83fe0ad49db8b7c85271bdc28b424b80da01ac2cb424985da4b3417842478b9e1a6c3c3423f8d364e6a0edc5fb0f461ecc2368448837f1e6c3c0869d05fa423c16a856d29f906ae127824d1f6502de7558ea104963ad2056c47500cf481427e87d280cb01947b283671eb901961b98b2480c703bc14982c080c312dc32584ae807f17cc01ec23b048206540df403ba7c60bca01cc015009a46a2017c5b30b7e090a00ac66b0029005e3f3851e802b018403281ab04f20054428802f00c6005c4a58039113634bc18983cc802f005c0308065035609e4428802f00c6098c19c8313060a274a01cc06100ca06ac13c81db007200f401f80670bea08fc2e48493086500560ed8015005e0d6c4b54015802a005e017835b117d005600a81ab10dd0056017887b0ba6214435c868721d611b42e9860907c2018403381ab03b60ffc24780ad002a02dc428801700ca20dc41787b30f46187c30d856d0076112c6bb83a10ffe1fa412381d91d3900ee23685d30076005c01e8065049e092412687ff1bd6387c6c68dd303ae0b741558e0684d7172421941db84d602b60568851005e076a135c85107aa09ac0178263067222fa1eac26b04b606ac01c803d1a5e08ec44d426b84d621421e6cabf060b0c04182435b86722142135c06500c6) (ReplayFast.packedGroup 6 0x343e1a3834d1401342e20c864299f3179c83b4ce78936478c6124cdf98c61f8266cc34b0dc52dbe1a3834d16dd33562eb89f297df29b42358a7c921f10d41f695248cdf0c147bd44e989d22b12325c3eb24550c16182890f15051196339866e88af19d4232419ba532066a099c13308ad17562ea864a971f1aac5f748878266221a0d4c1e303510fee1f683fa90f7183c5c7465783ea21ea164c6570591225618e8894933706e44cd420b8692082a45ac5f5116922c62e488b0999f0d241a28a329967174436549d7893607b2032c06513ad0b2e16682cb1df506762e4819d111d1ad635a8cb282af3c947ac8ed31e62055c79e4cbba0160dbc7b64acf84c6099c56743af82c2145a0cdd1ed03be0a4415d408980a202241d7819a997303649144cb3997632da648cff3192239da64fc3711ef1327699a909f0155324e213848a8887110c68d8ce6991332247dd494185522502648cf85124a3f7a644c2cf1e25138e27194b698d711bc23b8c6a98bb522c2544c5b86fe12a262ac3ef2535283e2fb85fd141d10de2d9843693b70b441679000938f3c3477e82cb1e0d094e4e389da8357098ca1540b7835602dc1298fd898a348343f14c4ba3da0afa004c1310011021604280aa84d716e41354c2989be13e2129c2531f45308e45382bc983f39841b68e6280130b3c0044c1b9f9e164c1b58ffe90f7064c43d4bcd8bde4e2a0d5c1ab016d2c961f59490960f2c945834b99979a2e6260ac5b50b86090a608c2c305e508de11782370b95303e1b783711fa5301e2da85c304812fe62db929c8d6f16cc9e446b58af615d465946498d6a192435b4bef86ae4bba11cc23922a12cce30b8b330af6301a5e6c36f06ca3fea596cd411a9634da0b3cb2d1d9d00ce0118166806300cc01b80311cb92f262378bcc97333d7c1b08f5297130ed49154b7fa8623b241ac4b7b804a53e25b6c31d0ced1c06380905513e52cee003823b1abe37fc4928dcc955f2cec5598575155d2da65b48ffb1e120b3c7d84b6996d23c041658ef696d30b341688fa896af0b341688faa967715ec5b64167804e059a59bc5b916d109263558248835b08e411881ad111e172a55dc04515752cb679b8f531e46055c7964b2586de0dc47e5419b833600b2583cf4706da3d4a57cc61508c6117c1f983b495e72a0419c8a1e95d7029403a4adba88a00b253fca7f144d2b460ae802c9577011c0218e8c94ff0ce455a4a7b81aa4162535c51d1fd9247648e906492f7032c05f8eba92f325ec4bc4a6986de39c2526d1a50155276e7a7836f1fa90f064ed905b078240f24edc3c7077e412a311c1fd04060ae2310c62113b6188a50bc47508de29824edc0cb018a395a311ce65017e3a4a310c0c7019e030472c459b8c46166c31049d79faa3d3c1b48fdc93a7099c1318ad0939f099c1318acc938f0dc41b68f5c937f04cc4df45978b2e32fc03a49c384ce098c4f049bf825a3bb2443c12f1d9901261338263110d004602480109377037c24a492d8d560a341774929925a24a24d9d32b1ca61b1436187ae935b0ffc27c49a98d861b1428b49a38dda1c0a4cfc5b50b8210ca4c8cf5906da3d32159c0ef056619da4c6c23329d525fe02380431d1d25ee0f481f31e6925e679f81e71eb525c60f9955492d7126c69348cd893623323e9cabf08ea11bc64e44478c261b1c190889b0cd25522004c24d00110036223800c8887339c221843f1d6d142627f87d30a11259635f820f0bfa4da4508461b8b46422a278c5d30f461eac20684f10c35195607785330d5a4dda30fc6bd08ea0f8c30f88090faa195418749518dfe543a4a5c1950375252627c84a9070a05ec1bf8432928300cca074001808a1d1c05980010e25057e33f815e927f452c282909c88c30fac30984609273013402782ec92671f8429049318d12425c7e345fb8bfa17ec2fb8b7a925b14042828bee9253301427e8bf88df31be411182291cf11be637c8e6c924b08a429f89f292432fb41958c768f5f24843d78aac924314142808a94923b14748294919806e00d40188e68921f141c2808a76921744fc90249098e0e4d9a1e6c3cd0fad241e1d7838692072cfc23a8b129203126c47bc38f240234623e8c3990fa2413a479c071251523be2e984750e891d6e3ad914a91d7161c2a548e786fe0e6a470c20303fe08ea46ec5e50c1a1bfc31e48db80160aec14881d691af03ac46e48d589ea49ea468c0cf0d661abc236926c8b47169c2d194649197058446548cd8dc2140492747358dc214048ca409f83e6333a005c28d057500260f287350e6e02c4004800b013d22de0fe82ba8dc71a8c37087db0a021aec24d84d30b4e16ac37190fb107d1b86280884525c21b8436f86a10c0e2e3244bc3e3275a47f23e3c7c7112e13ec92e86ab09fa134445b8a9f27c22a7403e8a84916f13f427d8611277a29a244bc4fb0f8e1aac27f8a7b0c2a459c9de8a57112e1bfc1978abc8213042417c82bc912f1aac8b384d1157601f4545484b83ea54f240cc5f31c81069e9a58079034d1f1e28087af89fa2a823d2c0870155074e0e9858d20351dee1ec84948edb521c10a828f258a17bc0dc91c08ebf147c5ab861a81af0fac9e180d7224e1182325c25f299d136635e90888827167c269440f9f3e3e442ac8f7e866b4884860829d111d0abe157840f11c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d4120867300ee0af457740778b7616d43848d331b961902000cd491b2636dc03b80bd0ce600146df82c109ee14c4186940121561234a1e843b000205cc7024001960236540008d6a81630d941b88df680030b1416f82dd00aa07c40008d731add01de3398d93000a39346db8dbf058213dc6ca80d10b6a16ec3208daf1b7e001c01b85330a6e500438093f9266a02ac03b94cb0a8235c438987331c4635e4058918f049e377a6dbc0051a65364e72689a31ad737046fe836b1c45238ea03814322ae305408a88e301291c062da85c30482001c1c4853116760dc43804d338ce614c429b8865124b0b049ff48df9b7e0af246bc32d17891a4600385311c9e35ac4928dda857f267c27c42459a660144027804d0ce614c42998bad057e33bc46388df11ca09143488e1511ae364a69dcd3b1b720d846db4e09802a2bba111c2232089381e29b853509f222940be4e0596760dc46ac4e01840618eca1f4dd7924a375a6accc15000e14c46ac4d73831600041b88d729bdf30a40b9899e8087280471140018086001c01b87130e6600049864dd5a28a13e26dfc007071216d429b81ff257103460c58dbf01a236ca580cdef000d2bbe9838b0115dd18e631c8dc09b5f001c1e18e3a9b2b36546e04d679ace38fc4928dd49ab336bc6ac89251b8d37fe02f80590929021e11c8086846708cc9ca4df5898a2a8260fc5e5272d29a65348c1e9a7f434400582ed0d5a400a4e3c5bb0b6a18fc609864293871aac86849a9888234fa168c9c32a85011e02380431d3d0b364e382cd05a122164d48df48b331b0c3068d0a88c3163c62c8599110a0f642304d0b8bce342c2e54dfb8b7206641ad4df9a10e1bb49804c07980e286417f8a2c9beb145c88f851a9be7183c2e584510c8518c636395030c62172a4edcfb713b63c326f8c42727cd1dae322876b0c8537be1de8e348d8b14cc36283f525e530fe61f83eb224e306a6f6c60d0c1e146222cc4590ad53346853803e85a30b447d7435b86b6075a5abc5b923710d6e1ad81de80133c7c7e290191fea002476342cb96ae0b2c78143c59d2e3cec7778f5700123d2a09bccd120a20f14819413382663d5409a81371da133461e183c720712fd61ca843097c700145f14b9b8aea15ec5cd4be3842a17cc35b8bf90b952ece5d982ff17e92f265e48be2807b17d401e4b2f995a11ac668493385f60c04620459f98c624ca14cd51f0532207c2cf8b2e879b0f348e84cd399a6547a6f5c7e914ad1ce624f84fd0e71300627e8c008ebb1a5c33d875c9a7f0efc8c54cfd809601446a5455b8ffa156a444c2f705e242ac4444cc584ba2c9a13bc2770c7924c667e8cc5126234fa600cdeb176a0bfc6004deb8602300417d8c489a7b160410287dc965b2cb469e41ab841e0d140d54de98cf61aba6f3c56d0ab53796342868318e50e061c080929bbb30fc893887a837f09fc0df41db8ba6076a6e9c4690b35264620c8d4c818736ec4c84009818600224dfccab2a65221e44389bf1da1333e0ca8546933f001c1c4899e9403333c5004c0786020bec5224a0194020d0c4ff48f391e64d7a271c10509c50ace60382b3047537460ff82ec9b9b19cc87f82c09b2336445f7c32f0672286a50bca1717dd308e3c78b7b1845356e6ad8a129817238411d82b50625247648e8f7686370f4492f41079f2a0c6c10d810700592fae6058c0117d60f945ec41cf839e3ca2398c6330c5650c20e7cfed1d123b9c80888030e62073a6e5c0e3215d37262f286d49b8b198c1794dc3851a0af26decffd29863d841b98fd69b770dc41b78fd0936718ec799401980320074054821d05e9107e4d9841e931b2634119802328b50b9e07f82e7025129a61b88a688ea3037411b87a48e8f15ec3a84003a06e418c29f8f9680031d1c00087130e6e000c9934db1a85210a401f4dad855a131a063c0cd1e923a547aa8eed00123ce2060c0c70182396a1a9c353233531660368c589b571c648b84da781de4dda114cda71cea08a47c14da7844e088c73547d18bee1f42066cda7019a03047544da79e92030c74a4da59886056c68e408581be021266ac3d107960e1a2efc5df19a9021e2e58087139534b60fc8d2c9b4719ec95e4da18d2e44143584bd58cfa1ac255bcbd90ae22f52550caa1156d367e7ba83711fd92a864648aa09b37131c97d4d9988ea24fa6cbca51065a27ba6c0ca4f14aa0e3c5254d6186da3d2255bc5170f5e4172550cd81154236046b0914f01de19e4a148a5f15262adc5638a310d7e0a0424c85290d364cb483f4d819b02343c1ae8f609b030d746c048ed86de0d9447686b29b2329741958a2e9b1b3dcc82e851d2099362e244848700e9362603893449acb189c6b24d8186ca40a26bfc213005935ee6bd836306c23d0a6bdcf5106da3d126bbc365205d35d61b88d6d86de3f326b2c62f1ac7037c3d24b43866e2d0a6b0c70320c135363138d4c9abf2b1c52f8a4902b62a4a6adca0713fe056c5004d558b6e16f43214c1b8c1e11fca3091d68b27164c60d8f569aa74fdc65b461b8a02126c30d4d4d8c5e172a56dcf131e42156477e40fd80662dec07e8ada8b1b182c2c685629a97183c2334d45800e0f141de8e369a83234428f4d378096014422f4d358936471a697d04720d63f12693c88f08c5348602e805904e1346e136826f00e9) (ReplayFast.packedGroup 6 0x2e6c5ce4423842e35fa20bc423082e10aa432c67b27490d6e1ad8a86906717742eb8cb48f4b0cdc5894787842a48840b993b08ed303bca46475181ea4e8415e47338bd2112a382d4ef0e0a534c15d47318b2a18f2389ca77152a20cc552470186722f4237aca4f054a28e206bc0d719e51a464e98b94811f023c21546778ba6178459f4673949628d40ad8a6e8b8b1a3c35685c48ce32e145b9815b16c5127652e8ac5093a2a422d6ca97153216b45044531aa0614c2000c0011a15166600085988cd7000461f46658002221232fc001132118c600086308ca700046f9464f80021d4200cc0010031107e000841e8c730004398461f8002306a11bc001046d17de0008d628b9700046a645c38002369a043c001010d17060008d6481fb000407e45bb80024c6a11cc001047106b600081ac8b6b00043d2433580020cd216dc00105b508b6000822c8b4b00045f245a3800246ea2c8c001117915e600091288ae70004a224541800238ca29bc001287514d6000864e8a6700043c341038002040a16cc00105b10ac600082b08a6300049e044ef80024b52264c0010af11206000876885eb000417a446780022252232c001219903e600080f888af000486b444b80024302223c001218910ae00085ca880f000433b435b98ca2aa2173c3a11bcd0b7e30a8d268593000436186e716d90afe73f921e849f1a642fb94ba848b0bfc55f422392662eca0f8d0d506b507ae0358d3c83c326fc22f41a785ce19aa0a5d0bb1bf502fe05f81a6800f17f400340d78bd21192068c66708ad02f632982c8816311e4635409b8476324204ad18316fd022e2e9861e811303ec4a440438086422a03bd3cb088d015624080d6808716942d140158d122402007c6690111001e1a290e2800b1a2447b4001898a390c002844b00010016000805b00be133c000800f00ba14dc2988015000a06f402d805900be13dc5268e49000e14c46eb8d68802b000402d805f099e010c726845b000239340588014808700042e1867300aa05c48998e4d002a199433989a323b2010a02ac5b50b76000400780770c82013431c801500a2351402a805b009e010400380370ce614c429b8def02fa026c98590d905821d048ab824480ef1c247264015801e014402685310a6632f40f589931316263c2b88e48800314c42da85330cbe000403b801502f605dc04580050da243fc6ce8d590a82001434880070a6214746b3408b80ee005404580830855022e03b817b0179005603b817700ee00540bd824e802b005403b80010b6a197ca0486d10116500a00ac07702ee005403b8095049d005604a80bd0116005205ec6730cbe19c4000866500ee05c427782be802b02542e185b5048214dc29888650a66163c00a8673138e07c204ac17b00ef025403b80bd000a4b3a05ec077012a052c00a9337175a1c4a03bc0950ce614c429981e1000a05e4068807716760b0411189f309ee02f46778aed15d22b745738ae0817b001405e40d181a202520f0c5c30ce616d40a5824105be01dc0f042df8b8616d40a582410ce614c429b886503c30b04704414b82f20256000809503c2001487f8dcd029633bc00a81c194360cb44f1414b800a37340e0814a83c3000404a81e10a6e14d40be88a505be116c4cf8e0685bf16ec33286f50f5e39420f0c0950002199433886730b6a197c0b984ef05be0784203863b084e1b4427c4407812a000416f80dd28064a94138414ba2ae052ca0141e18a6214dc98581e10ce60b042338cef080e15cc6e344678a6214dc98586730582164216fc6730cbe19c4000866502e613bc04a85310a6e4c2c2e180050fde13e20f0c4c903c2500a04ac5c30a6216d404a82df048201dc70242df9a92025400086650ce2170c339865f02e613bc23382df00ed119e2e185b5047a16ec04a84670c82109c06f86730582000429990ab193a37c2233c5c30b6a08f400085bb0b821c04973842719260f2c99a84668e0319cc16080010efe500a04ac7010a6e14c42e185b50482219404a47018002199433885c30ce614c429b865f02e613bc04a886505bf00146ea40959a9219cc49240018002025416f85418c76116c00284f722c90b7e2628e4c838316d432f81c0812b02540bc817700024cdc5d68c15259d025616f80950b6a197c36884f51a761bb428b409585be001400082030a8205ec0b8814322ae045498480948a830b7c000800504063734a00827085bf1c0400a800105be15044d18d3a8e2719cc15d8c1515dd1c0600080150e0205ec0b888e28e0314c429b8701261637bc0be470185be15044d182030cca19cc32f93250582559469c82f68a8316ec29885b50a6614dc31e8e55165a3934197940527c6303452b42df8a6214cc26490e68383001470086d0800300040bd81770382093e1278d488383000400a81c10cbe05dc00285310a66163c60f8d490a6e14c44328007071214cc32f8b5f06ba35aa0e0c00102ee3524000817b002a0704127c531280e38120e0c5c30b6a05ec12086730a6214dc43281c1182607c615d8aee838316d429885330b1e16ec32180b1934602c46dc83631b6501de33985310a6e237c0e04001898a170c33985310b6a14dc7268015000205e41208077017a0af40e080d116760db470640d18a6214cca09845d0b2902f63398db7028e36fc16040778b86)) (q (ReplayFast.packedGroup 6 0x2aa2369ca45147e1b4c5204693867228945158cb3143d16d628583d30af2008c10a8f95053a17d42238577030e02a42da81848c4b0dbc80945b58832061c62a84c5123915de7ca9143042a1fbc0d980a9053a05c408c8de1299a01c421693df0a5f18ec830443192f643c21e9c5bd0a163e548a182150fde06cc01581fd064e02a4297925b086205b46e7839b07a616aca2885768b57183413c45778a3209e4314891c8a5f450c10a87ef03fa039431582788a17142c14ec29d02b24882285c0a9042a4cfc45890f90fde450c0fe85f50a5e421c91082951106142a297c0a9042a4cfc45890f90fde450c0fe85f50a5d15364e48bbc8a5f05640ae850b005a18ac5fa450b91623ccc13c811901c24f0c0be839515a1141e5ee8c1e89ab014c1978cc689870d0447b44b38bca1bfc94b4491a1ea1f5c3ca9261055a12d223cc95b130e269c1f289b888ef189411b423381ba08ca233c15b0ce62afc5858ab2882718548a08a9b244d0e962da817c870307dc44a431da1460f64152c3cb0fd10a1e1d28577262d074e1a382a50be213dc0e98287285202a45cb832b17f60c745ff86370c6a14ba152c32b065e300a0e9c6970db20a941a385f109ee0a1ca1480a924f62e5c32d832b11b22ed45fd8be7063a2ffc6268bdf16a21814838820f0a0e210c47190dd0ae22ff40e991cb1b6226cc6c5431da51a33ec2348eac850f0cac572428581f22df42a641e98c1a4ef20e4c6c7042a10ac18e90a923da0e042b541c78be60854077828f21a6521ca87842908ce06c48544155a4424214843410f86de3a92076c51f0fce1f8c3d187d50826284201bca6314de185c27a805314ca00dc27d84fd196201f404e403794ca131430b84f500a600dc0768cb1185a01f49498b7518c20cac1318bd11fe2543c13940ed8cfe1a6c24c81550f961f343dd87d50f7e1f9440e84d509a6538c41085210a3e420411f846d07ce03b408784770f31055604087e3103e0552040c69b25421af433f84990faa1efc04084d311b60a042d5881482ab147c23b852103121a6c9508b5d0d7a19fc24c90812aa60ecc46d84c70f7a34d489f85ab07ce135439380f10179020624c87d50f7e135426994e3010203c43a98796806f19fc34d849902b6311caa68037103e20743ea87bf0f76538c26192a1214203ac1bb8a670d7a13542698287199902ce38390a68163071c009405394ca1414058861700a61b6438384c520ca145c41184f50b721b52058c053062a1d4453286a1016202cc27a85050dbe210441f88450f9a1f5438c85210a3e062c0e48ca1194e127c8a68155077e4cc20e4c05314ca1d4405880b30a0a1a8436f88450e3214840c5851f107e1f5442087cd09ea0c5424c92a121420efc53381558a0a135467887f101e211ec1f491cd0f6902ce2f286a10dae106c33086630cf24b4c28286df10821e6c059815517a2420465741558d42141436f88410f2a127c93a88cd0962061c58640b3979e420465340b1862a253445f8cad0d42142c36f88450e3220fc3ea88410f9a127c26a8cf109a632941f492752542428428f818b01e20efc0aa847b0f421d5a029c90103d2014c23c80b10ea2299435085050dbe2104422879b0e3214840c5818901663284a948cae8167141435086df108a1c6428f883f0faa21043e686d9093e1354678914d0fe2130c25f815302a20f9c1df847b0f721e443a583ab023a204c0e482a5129e1c42058c1e9053e1d44532856d0162124405990b50d42141493a86df10822114142879b0e3232dc6548947128a12cc28f40b3893203bc14f86a10166179428292750dbe210442282850f2a1f343cd87190986147c349815f065a2c42349c6a1196e32a44a284b38cfe33c4468449183d211e697b84f508361794059c32d161d02c60f480b109ea106c2f28ca4816315b40f48a6501620cb458240b18d4242d449b893b1942328c24f850b18c6329c67887e1103a148433e8d4080a724040f486d90c2e12cc029832d10322c12029ca65093215b43508751220220fc3ea88410f9a210c86e81e9053e1b6428290a109860cb49638053216a24fc93a8285031232a45bb89450fe20f9c058800680a729943508505220221043e692a1107e1f543ca884321ba2c2424888cd02a605443f883e7127e49d41428479031227cc9048acd071206ac00380610166424c0e380530e6d12ce53286a10ea24404420879b10861e8c48081e90e9e12cc5829529162112ce259950e850b21043e685050d424a8424c8795107e1aec2948689102a0a146cd44b38db21a4a0f4c75114ca0cac2598bd70f8a2f62058c1e90ab202c23e2c6a1220221043cd87c5124a15eca148bd2924b54a45e744b3865629943a8850517b24b8442087cd046a2ec42f286a1179e238c9509493156e2f4c34784c709651f165ec82350d4213d45e78bd10cfe1b843e087c511b5240653286a116ca31a491788410f36240483f8bbe92032d9453286a118d248bc420879b0f9a1e5436c829f01de453c62f84f50cfe551c46d8c6091ef053c4664751869a280a07fc12901fe1d422cfc49b017714042cf408f811a023c05d48e38d2e2b5497048df8c16161c72548db89fa127c95084c7096122f6597847508de325a44ad1ed11b5090668d85e9042a520c120820115d522164428399174615ec5d24885973e) (ReplayFast.packedGroup 6 0x181435d804b0806014402783c10cb20abc4d585290bae027c098903d1f7e11141878251117104c6025840300a2013c020804d018a110421e8f131f763224187813104a2074203cc7fd0d760124025840300a2013c020804d00ba017c2aa82872422165456d8131110621244358895207a031421e89710e421cbc39b876104420124025840300a240f4062804f1f761914295801d043e06a4207930b00f23a0a110c051009e007402e85df037a27cca958221081d225622085591f7d21ae4359316910715c4406886b8882416a411c341227620fc38a88410f36181443b8051009e1a5c411867b1b4215b432c8883244621aa441d2691355208e028804f136a2f54911856d0cb2271240cc3412276210c3fe80491032275441188211105208e0249387138a0be417f8301121a23c4146921310462b2c4cb481980924e1c40c89c10cf6220c17c82ff06760c0448288992ae62392441c6050096100c02d805900a23684441856d0c8a455c85a91869033206443b48918ada37a2411c05900ba09c43224819868244ec420879b0092208c40c4883a01a1104802482380a2013c2b68cbd20cd206634f8de882eb0d044b4896d0cf64b8434b8843108220fc3fe879b0e2a49a44b1938712ce05d435882f90676224445791d311f6468cab988ce82eb4e1c4b3883f0e2a25b44b4867b00a2013c2b691fd1a5e24d42798961110625b2024c0490d9205d438142d3852a47620bac81905a6014402587ff02e90b4e40c889502eb1b0c37686e502ea0b4c43b417580b60174188831302ea170a169c85b009e013416982ff16d2208c1a4884e912b01243648709103213ec66b885590c6115643b885923e6219a224c96f2496256a024c877009221fa20ec51709ea425213dc27b130e234c47e86810fbd09ee13d86970dbe21043cd88552aa509ee3be89108093012437f8819089213d428b404980921c1c22a8cbd00b6016402e805f0b2e32fc00f8397241209ec27a841c84f709ec03e893d015a25ca13dc05b00b2017402f919112ea1e0c4a140498be213dc22a8cbd2852017402c805f121e02a413d80491fd5115602d805900ba017c3838cbf0b2e26f4267889509ee5484189845511d122564a6801f00be26041cb8ae7241226c2441d20d12b9215618082ff118d208e028804b1ff2110475748218cf619fc4c248198096014422f885b00a2012c4318503197a41023f0c051009e182ca2f43d38c2e016402e826307a50e761ce8d1f20ba13d427b8d0d19ca29943d690f51a261f5c89f87e1073a347c34785eb0a4234741b78d50873b1b243819064868713d41a18a4514861e0c51f848f180e2ee21a1c4f50686296452d878305fe29542478bb8868713d4a4a83ff02b60d0ca148ab3073a0e3c1ac901c902b29dc5308a7513ae29e2409caa7155215ec55147e984e652fc9b347c98b0e1f7217dc2ff05f628b23bdc01f004a00a4015821d0811037e6628b8a8157037c05542a5892a1dec15247c5866e28b23dad52114591e861958afe8cdf19bc2e785d3185d19be3d087b500fa309c5b08c310cde313a3dacb5b184230ac61b866f8a5219ba3d0cc4900fa30d23cccd4722f51e5e4cd84c88eaf0c348098c0120c91d4e27c90608ea3542c943474fa4f20aea328c3eb0ca107ae0f582788e9703bc45384068da717d4109842a8d7302a459246938096014469b8cdb1bfd19be23a83e312c919462fa842a8bdb51c43e486b88b6b449c210864a835702fc0d54591983a15de86490ca8a5f432460e451d89360f8c922403da4fe4d741e880a926b24f7c2f6803c8a1714043ec88430ca2134a223c267086309cc9b340db82fe060c06d818c883b163c557905e88131b042f28590880732f476143d384f24d9a1e6c337067227e21dcc3a902f90b4e49c88548133183c232401183e6004203cd41107724d2c03c84030812456c04c42379cde3a8c7df90731f7106ce7ca86c7111e08dc30a835e826b142c01182151f2a0a742fa83d3088e15e49e59143289a1fbc0c9832701520ffc10f8577036650845818185083210741698225214a189409a42d38a16008c10a8f95053a17d41e9844701520c9c2bc85772796450c0d98b03030a107420c84f707be0d04a26814f0fde064c16983cd060a10c45128339155510c626b87db0dc22b2419c8a30879b508430c8d8f180e0f0e808851d200d0b4e8a18b030152061427b829d28420ffc10f81350e06186489b413592fe3b547338f671e823dc47ae83c303ce04d421841b38a160f4c2bc8023042a3e5414e85f5088e15dc8a180a9036610640c293650a5e45da0d9c50b07a615e410a85f50aee1fbc0d9914301520b4c0c2890f00e245ba169c3cd0a163e5410a87ef03260c9c1e98579279606cc27b816d0b6a0b4c2bc86930a3219ba365c2a9098d1a4e30c8c071eb90b4e16991428b6b142c7ca816d07a613dc19386930af216d21e6c3270a160f4c2bc8023042a3e5414e85f5088e15dc0548187030a10641e686cb0b6b1dfc48e85b50a311b2e0548187030a13dc349c7030b6b186418643cd830e02a42859143042a0f4c19385790aee061427b93cb0fde064c0d985b505a70894381861905a62a4419c8a2085a71a4c5238a81145e2aac55a82fb04fe13fc2948f051f5a0b4c1e646938d2618dc3ee8af30da629fc4ab85d70d96))) (q (q (ReplayFast.packedGroup 6 0x1cd4491401d809a010400d84f71bfe179400f805f072e013c0258059003a01740249297051e521c3b490b92571012600c804d003613dc02784f500ae0d2c36c82fb00b609ec4b5804880b728b437189a480af23f447c88ff01d61cd200dc04d0096016c02b801b0232036a027c04b009a016c020935f009e0064062869f0bfe11a4433850100a1031602d801b09ea015c08c817e809f0104027886c80a3427436d404d809a21fa027c05900a2013c02f945f0fc2184c249404d865e0134062804b10a6215c14a9221066e2132062c019018a0d2c075c34d1151031602e805b009a0c4c00c86d90e0601440278339145a231c34b867b05f649ac9978faf200a1ac4474856d0ab21964472404d90fe006402686970d42264a026c04d003203ac0208469018a141484e86de809b006436c804d01d7012caab828f2442006436c805d00b2540c3819367109e0974426405780ae010203cc63b0185015ea6a9521083618bc6ff404b8096006436c851702c2215c197887f06560cb442992f7109901361a681748097006425780190db2012c433816100ae0d7402640578082016402f84f309c2123467e8dfe809b014402690311e16408425e88628097053c00c88cd10c101262828988803306a403c804900ae1b0c02080590096017402f849509261a4c1ff843b0c2a1bb44278279003221c442b8263068a39cc3aa8ea6818b0cbc48f409f878a0dc47f54057813e0cbc42b40498d8601e4020805b003a017402b8049051e0314317863b0c4e18d418887690f1e03ac95c8215290e05bc9d840eb80b601640c68041003e017c2128397082e35f40c0831f0b25031602480590082014400d801f0096017c24986930ffe1b942548532813f1bfc43f404980ae32fc02d8051009e013402e809f0dfe0c2c06289c5121a23c402488c113aa2eec13f8ef51f4e0d243408de329ca12e44cb40c5813e010431d805900a2012c02f80c5228612343ff886310ce13f422a40c586720cec445409f80ba0164020805f092a124c30a857904ea1a4c376805700b601640c6805d0616017c2668dbc80ff176428e407980fe0164020805f013e123403c84f31be232fc234805b099e031407589730a122572075c0590082017c24683ff0096100c2348b470eaa3a2a062c051134226241eb8960813f32fc02e805f013e165465e8051009e419c436409f8082027c23f805100961ffc03c90a709f1027e028804b0ffe01e465f804100b6016402e805f092a1a4c27b84fb197a165c04f804108d203144d0897d18a2147a062c051009e419a04fccbd00a2013c83389c480ff01e4096813111ea027c4ef807f134e0104234805900be12544e884210ba2261c8368685106e03143d192bb01d615b43a289cc826301fc4d3809f13be01042348687018a03ac4e6812d13a217444c383f913b104b603f809f0082269c234898709f211fc5a3896e81d7014402780eb0b0e1962075c04108d227448768999107213f48fb40c580fe269c04f89df008211a402d8051009e012c02e89b90bae49a441b882f0f4644fc4d6895b130e30944b78cd713a21c344e6861308c2159a04fc07f134e0104234809f09ee256c4c383e3214e26e49238998813f007402e8b9729aa48dc45181bb11ea26e40d28f9c80ff01fc4ef84f500f101fe020809f00fe11fc4ad80c509f611a44c39249247101fe020805900be01fa062c09f07ea010402c805f19fa01fe03f8494813f010402c805f091a01fe2798079997a4182024c07f11810106020804900f101fe4e281cb121901e643883d3109d015e355835705a501060248079013e010402b807f07fe03148d8909b0d5603ac27d812d0a222152096c8fb115e0d3c48a40eba36219a402e8cbf00be18343b592731a41031602d805900ba017c257888080ff01fc66b885880ff027c42d4057809201e402d805f099a40ba020c09f00f2185c024805b00a2013c020801b003e012c026805f080621fc2f292970262429c08c91db07363b5c0e88f0d204e3edc8118ee31f1e407c06283bf01d604b40c781e306ee1c9402b871f13521c3c3bc8401071e101403f83ab210626e20e8c87f026206a41a688af02ea107469b41a980b6016402e805f110105d64618347115904c6853805d00be32fc2ca88dc80f3012403c8051009613ec221845f00b60144026805f099e3c7482184bd12bd01e6024805d00be01e40988175035232fc04f896d11ba429c2ca41a9813e25ba0bac079026205d4025804912de0144221851313b219ec02d805f099a4184279844882eb04c4024885b197e016c028805f099a218c1eb886c826301e402480510096335ca9983f510aa012c028953307ea07842b68cd700ba017c43f90a708f232fc2ca4079809201e41a08cd7009601440f0856d2a660fd4098817513aa260c4d2928512a505d6970869710424e62098c04b00a20784307854f009e017402f90a70b2a51f42b540798682012403c809f12d22574970883f0faa372427b84f5126a43d44b0409f8092017c02d804b0806014404f8441099e410a04fc05b00be3f0a03cc0490096100c1a0804f009a017402f81752276210c420883f0ffa1e6c40c882310ee01e44da809f08823c547df82cf121a1f842ca88831389027e028804f009a3224406890d0fc2271203cc6970fe601241a080791122) (ReplayFast.packedGroup 6 0x34c467f8c6701ae33721f5ca491abe55443be8a9287a72de41d88ba0878b0cac5ed40818f7602021e0c307036e002a1dfcc87065630121d8cae70f8e1eb21cac69725564b821b1c8ed0a410d4627b8c3a869f13141a4c6251eed00f6913803c848b4a440a3900e82b7056c553817525ee0d3a0adc4d1151a091455f834906a229640ad8a430d5629b4633807d14fa429c8b38ab109f61eb21a8c2452a420d3e3528a5886933884546824514da2b0c5b78734848b2afc54684d1048a053c3c49300848b2a341a4824526010d262688788848b2a341a485f30d82543c36a91f9214e458c0b9893106ae2f8c521830d1e66351c12284aa86931b64383916309864c021a1c34326a64f7405484f70be6351c4874343815213dc8a28db126b23ab219ac13b26bd096612c8a20864f298c30b86d91c410c3e1968c74861709cc48440b38c2e02ca17dc9cf08610bd61f1847509e10b7e306873285a71414a8f931122bd0abe2df85b90533036423242878cf60a6213dd205243a420213ac4c51b19057e3e1882502bd096614f825904d70cdc4f642598c2e1c1c5478a0714420c0434085fd04c60cac52781350c32298c51c95270aba0d2440581bf15150946547861704a228841808a0704c64d9c7998d4722ae12aa128d50f048327b411ac617088d006600c874a807b006401e41b3803206ca0e3c019038d04d600c81348443006420441f18032108a0f1c0190481035e00c80d683c3006416f41d1803237d20e5c019154103f600c80fc8377006468d419d803206720d6c019035906d600c88ca8353006419a41a780321caa0b1c01902c5063e00c842e82ff00644644175803222fa0b7c0191061059600c86f68297006445a413180320962096c0191155041e00c832681eb006445240f38032227a075c0191139036e00c889a813f006444940758032201202fc019111d017600c888c805b00640164059803201d2026caf71ee5003600c85e70d8603bc026800d0dda1b9429988a1255a434c28a810308fe12a402e837f22a5003630680590dfa036c2f386c303d2013404f8c1908ca477c73f805f0a661bfc14780ef001a522c1d8856b0b1a47b499240db803223142a0400d8bce14cc60c90af001a2ce423291df01b6085418f9187030205f415a8089045211a44f789eb0a1227c206dc53301de036c0819556801b179c60c846523be2ce460c90af001a033620f82f51b19003673f83b7167230648578215230e0034063cfeb06e23dca006c0cd02f6109c0628f6b1da23a547b48eed001a3dd2062c371017b29ac7f1409f80be016430686fd03d2013437f86c3017a027c8ef80d31bb9027e00c84c50a6603bc2f3808f0f1e03e406d8b83118a03141bf8117013e02240bb845b1aea031a04fcb3708b64d7c04f40db8bce15041c2842a817b016429981e9051e1b0ca4580c50a6e02f2062c019051e03bc10d8219005a03e415e40bd81de179c30686c30a8210ac62e884701f2312a02fc0590c1a1bf429981e901ea0404a10878e80b7139c8154059809a1b9c869804d098a016437385e700b6017600c8219043649946da92ad02e2056461181730eca00b413581ff072a06f202dc5c9086a36340b592ac80b3013437392650d52199c361847f090e0edc02c80190c6a03bc21084190cbe0e1c2a5821b043219740164059809a1bfc22d86e7098a013e81483631fd50136027804c80af0064103928f085e0612026c0190c1a475c2f3863f0c860f64026909b236245cc976882d0cce4d8c02c82b707f6058c28a404d803218348eb85e70c7e190c1ec8489051e4b6407781a7009a42cc9b1805700b210bc15b83fb20c2166418f810680b3006414782bd0576080408b8d8a80af2ce404182bc809b006430692d90cce44c444e804c809f0064147860d25b2179c0278f95290e44cc0f894ef0e0a1724a6987c9057607f41388d8b27864f5431e404f8032013c14780ef0bce1834361831f02ca10ac1f680570d5242cc08184a880af0064361860d0bce0c7c21583ed0ae60a3c96c88b50032179ca7794d3057a0aec07b81fd005a09c46c581b500da1cc2027c60d25b2426c6da804d8bce1b0c28a8c550c3e1b0c29b8219029630241e7860d0af2475c2f3804d0d521bc4335882b02e64bb2026c28f01de1b0c8f487c90e09012e1318a06809300645228a391476012c5238617009a1aa40248a350f0602b451f8a3d0bd6144496086c5118a0d0a024c04d0d52291451c8a3b0096291c30a804913ca013c2b6857b147e5484725404faa5220943d185d513fd01260258a470be21aa430a86c30c2e15e40248a3306561e5c50c404d948a28e4262867f0c2a185c520857507662d3c41289e50f4623bc51a857913fe28041ac8263205a1e647eb404b9476291436486170096291433d85d121d620e438c882f227e20d43cd87cd0d3610ec27d8511147a547c39c87f127e615d42c185210d6603cc1f3846d0179012e6768ba71481012600c83eb217e1b4c2d08422808315b485a8884803f1834215401d8b9e1c3200dccdf0a3d0066027804d0032006c27b84f500ae007411a89830032013c026801b09ee13d402b801d06a208d426a87351349007600c804f009a006c27b84f50082015c234834b003a24f44ba88510a02147a00ec019009e013400d84f709ea015c1a5801d1226)) (q (ReplayFast.packedGroup 6 0x18f431c92d70cc6196c6e484f523f2429ca87821f06ba055439990a902e621bc161802b05e6024c3bf843b19561ebc0888e88800700c406b815b0d821bfc05e800300e601ac13690c3091a00cc1ae8be304da0a740d69482806709b41e0806f00d61314019803f01ea1bfc035806f078200cc46a826d02861ebc01f805b03f2145c6dd414383ea374201fc8e1047607d417640338cb6198c444400382b6035c0188003006600fc07ac6ff24f605e446a851701e904fe18b8d8081eb1bfc26288d50f5e3dd201fc6ff0cb6198c36680f5007e0bc400781d081eb1b3437f815502d60742019c6ff030e00cc07a8154806700fc1b2803280b749ec0bd88d5043e145c7e08f191f2e132c773403f8dfe0d72019c1870dfe036c3d784c50dfe145c02d863b06e23f6a001c15b01ae00c426286ff006613d4001800f007e0b8428b87af1eea0d94815403f82b600c437f80d70006003c01986cd09ea02f426285f30d8200fc0be81030b461ccc1c284ee82772ab45438395155104ce75c80bf1d09044605f8ebe807f0a140a182fd181603e415881bb048618ec70181f107060f72007d3371b96430a001c6ff00661b3427a80bd098a17cc360811106ba0bb409086ad0b8a508c0ea82f108ae0dec01f85f302420b0c1218217001e146418280031f2e40441538a268243431c6ae41118dfe00cc36684f5098a17cc10f86c128ee0a540aa873317c642a40b6817104de18ec2d2814d00b20eec08882eb0a2e1ebc0238abb0c42221c744836f12f225047694111852a13bc1798193013d00ce2f9842924f650a432d866300660bc4179835d058646d2019c147006502f637f952109ee02a493381350cb6198c1ae82f1028e2384019cd83030900c6262815b0062035c36080330f3e02f4062c28d01de04e42dd82e5057902f631b85f308360a343c392630f3e4bdca9086350dfe00fc05e8111024205b4062412186ba18dc9d8828d02ca0f0431a856d02fa42bc70c806d0b2a1ab417b85170f5e1584a259041102904460bc80c4817b05ec605403f86ba34fa019c15b006218dc31a86ff01ae02f40908111007e056c06b80310dfe18d431b80bd024204440198132807f50a40e8941302d600fa099c6370dfe17cc36084f50d9a05cc2d193b104761ab41ae8201218e0bb2088c1550222504c0998db1276200fc1ae84f7042617140fd82ec826705e493d865b0cc6553a090c6370c6a1bfc0a3811181b6031628b87af018a3dd207ac17303a1036e27a81d0817b48b40ad80310c6e18d437f80d70be602f40ba88d509ea49fc32d86610cc61a3c999835d05de0b0c2b0934f047a0e1c276821301e902f686d815b006218dc31a86ff0be61b0401980fd017a29ec09d818d014a2fe428b8463060a073a05ec03102b618dc31a86ff0a2e011c6b083730179011e1e18f548067056c31b80d7052a1e1c7f5836d201d00c606b815b0be6087c36486c11b92543c96b91f9214e473c27a866303c600cc0388073077642ac1ed83d90b1606343219013123a169406d83a90266044418a949b28ee42a428c82e9046610ec018878b067e0dbc1548ed4806300c431080470e46079c11b4111a5ae37241d486c10be601cc32185a503c601c40c6950f2156404c27a91f9214e473c10f80fd02fa5154088835d06c240ba088cf2b0266404c4ca8eeb05d20aa44018a2d0e820dbc1818e9902ce05247b340dba026198c32d82c500763c7401381190d963baa019c1e31b9213d4853950f027e051c3bf8207031e0adc01c812128b22474019949b0a2d00cea87813f028e1dfc853820703c6063c15b80390242516448e86c10be60be496b86611b9213d48fc856d058a087c06d817d029e00cc2a38243028a1b741d08eeb123a13ec78e8111045e294c1958a2d17f637645f9422fa5921f5c3e6879b045e0f9411c832b14a908e651694c917e108be532933117d60cac63441458a2a247206dc22f02e6036c28a412183c64b5c33085f323f2429c8e7950f1b921b04a538cd1091a05cc0a28121269e08f448381f08243333c0908238827f078c09f829683c7543c035826f014a334209fd2d70cc6196c6e484f5214e543c2f9949b215205543c381e3058605b4a2c82f3027e145c48e42978be61b041a7842b25ae19846e484f5214e47e4a8783eb024206ec1dc817b02e6036a090d4a7047a113c161820128be165206dc26d037626342ca829701b604840a243eb8be61b041a78dc909ea47e485392d72a1e536c32181bb077205ec0bc83eb027e0d221f5c4c502990ee6331865b04860ee4608434fa5ae198c32d8dc909ea17cc85386c10b9208541a7945908ee06ec1dc82f305e215841ae86dd0a2a141a1dcc13b01fa0ee21a7d2d7199e37241f6823a81af0d3c36c815b06be035ca9084f706a204d467a83eb0a364ada1f5c519060a40c206bc3eb069e1b641af815b0be61b041fd8175042a5544679815501ae4f2ca13866302ba05cc5f1824304de18dc314826d0c62451c9d443fb869e1b6467a835f07f610a41868c071ffd0fee1a786d907f61bd454743fb89ea0d3c36c8cf506b60d3c39a867287d70d3c36c835f2a1e458c1868cf5180e40021a7c15b069e4d440ba8d5e869f056c1f58995069e0d621f6c17904a50d3e0ad8951061a1bfc283945d1bf205b41a743eb9abe554409a83eb1992) (ReplayFast.packedGroup 6 0x2f49398077032e451c904856d01861f6402d80c08187185c3d18a170b35030645e8b98817b184422586a9039247b422c403d8be600c401980390c22112c354861902ea000c30b86c124ba1bf4366803d17c644540b991ed1f2a06a4423403d853a07ac79980a501c204640be8c5d059100e601880330c320c3409a8215053a000c30b85f3007a00e4a40824302f205cc6fc90870366351c799848b099e02f201ec0330062186409a80030c2e17cc5cb9429284e2ea4376803d0167351c79990a322de133c6c64039806200cc30c830d026a085400186170d8200e4939913302da05cc0b88be31a8e3ccc851917b099e02f430b93f9214e3bac80982a906de02cc7be403980620a74331829b007203040ae802d00621b040b98be302da17cc36880330006185c09a8619061a351c79990a3179a133c1be844b0dd202f2060c5f30066000c30b8031026a1b4430c8df9210e1bac262803721f206a423a83df091617ec27887e70182061c29240c1861a02f66038046807300cc01886190006065c0fe9413007102ce5998a2c80f3185c131888480b74b2426b83e314c500f68f080398c2e163c1868c07155e303c7ad40338062055400186170d8200cc12d8be302e631ba019c03102aa00c409a81750006185c3838c6f0a2e4d9c0b68d471e66428c267891c8063000c30b8033006200f427a8a870072429c03e805a807300cc01e84f5150e000c01c805b816628b201cc4f5007213dc3c18036807b00c40198003172e49eca1486610cf2016c03c803d017a489c060830101861e0c2bd8649104a1e8c58d8a608187185c2458c9920121dfc82640c18c2e122c3e98a6f01820cac64640c18b9e185c1c784b70fa20dec9bf832b1bd502f630b807d01670cac642403da4f6198401880030c2e00f203cc05b24f6198401880030c2e02cc01ec03d00f102cea148003143a28b43c18a2680b7016c0014031806600c4001861718de13d41df405b84b2094201fc0f9020605f2019c0330062000c30b805b007e31bc27b83c4807f13440018079006e298c0018617172e01f401f40798006185c2f984f701524f741a194ff0d7211f41cd8b7b0302060c0a0935e80b700cc001861700b631d45318b6709ee4f741a185fd04c631cc9bd86b880b700c4019805b09a2000c30b85f3093601e427d80b309ee02a49ee834329fe1314234845308fa03b491f9449110a417a059c4d10c2e31a403e80370da901e60018617013a01e403e8c6880f3000c30b85f30d8213dc05493dd06861854a7f86b90ca20f2414c944a80b7000c30b8c6f09ee31b2019c03100060f8c2e9805b08ea01e463b8b73142220243d3840d071e00cc64740798006016c268861700f202cc03e892f12562dc400984fd18f902ce23a85d318ea245c48d8bc116ce1a041808a1110161e6ca9b8a57002613ec3e3857d18420d040df40138ba611d450888090faa098c2fe83e3011647c426b820d04221284251801280f3027427d806b015a31c2035c47515e9016e00185d3043e11d402d85fd04c6083c508808b1012201c27f87a70ee206acaa0405b80060ffc018805b00d602b45c0406b800600fc268861700fa1e0c8538a0c80b72eac0198b8507a619c201dca4b16162952018c03b0062016c6428c7500061b6430b806b18d213dc637406b8a0217e41f18b0b0a160bd4646405b806200fe1958a2c806300c401dc4f500061b6430b8c6e8063000c2fc85f300622a1c01d85290b9e15ec33e83271a5600fc42187f30f4613642a1954b0c3900fe57e93d8807700c436c803318e60cac5f4403180061b640198031043e00e46958b6b068e0cac8ea81d317a100e65a48c80806702cc00140318d2e17e436c86170e0e25ac877850123f2429c3948d528007056c06b80030062183c30686291b92543c27a83050a3200ccab28b031c2500ce307860d0c52372427a851925ae198c32d862b04da182c2f984c5123a05e499b812105e500c6305860d0b7e1adca23884b006617cc3328031085249ec0e881470cb63712019c6b7014a18342df85f30cca00c482c81d08063131427a81790f5e367a001c0030062035c0ad85f30066190431e8b0311ba13140e8803909ea1b343d7803b027a33a4023403b898a04e446e803903a213d43d784f70d8209b410f80c525be0494189817d02024dd4023898d06de055a019c0030272035c0ad85f30d8200cc01d8507007e1ebc19a81d109ee362406292df024a05f48f393e70c9e42ac061403f89ea4adc0e88d8926bd00ee28a93510a3500ce00181390062056c2f986c106a2120c01d803308a21ccc01c935106aa03f4327817c8073036c28b40338006056c241803b090a035c360850703a200cc01c813d05ca4fb436685ba8067056c28380030076074427a87af00f200ca01dd413116500ce28384c51b9213d43d79064800700c406b815b00063724a8792d709ea196c33180330fd60bc43bf800f05261ebc6bb8f7480674b5c33186610cb6372427a81e30be647e485391cf0d8200cc28385151f9209b431e8639058a087c21d84831956114c2628059085608b432794b1070e04ac10990c7123207c401d8113215e00fc060806b00b63ba476e8ed90ec63b92035cf1b1e223be43b18ef280b736b474d80bf1cd500fe2628ed11e723bb42658f2e80673f2413686c10be6)))) (q (q (q (ReplayFast.packedGroup 6 0x134449487ac8097000c3f4403f809603bc01f8c1f15262a1c280805b0fb62114671883a80b72a1c025952114c64814542403f807e2a32025c00304d6288201fc003150e012c01f83150e76217c42e8013140d012e12c8240809317e41f182f50a15010638387e8807f5484531403d8dfe01f201dc46b10361ec428f403989ea104a019c5050cfe1a6c92b836280634a9459c848121c900be27e869b28d60dbc90d40198cfe1a8c35d861b058e25aa005c6890a8a12b2001c0310be6000c30b8e410be600c420d80190cd2002c0db9371058205ec470400b8016000c30b803100321aac33487690372163c2f984c5252e1b9c0e38a01155e40b200cc00b006217cc20d801903360a341e0802f0cae04840bd82c0805f002c36080310be600640cd83c1218e170c97b842b070a009c0ec401980621b0401785c30f3e0a3400580030c2e17cc01c80330b1e548400c848b00824a5c01d803d155e415a01ec6ed1b520bda01dc6c1006203bc01c85f30006106c97b800b00820064a908617091600bc2e1803b007e00cc70183c10f3e163c10f85fb007a096c6a3915d099e548430b848b006e549c40581330ff613fc5578712807b1adc079808f0706039c26283dd00b100ee3cf86170066087c8b7818d2522035428a803b026613fc2818a948077185c2c78fe500f2415a017c5f30006185c018800b007200cca90801900824bdc0e39297005e0d648f38617091654340db8bf901de185c2c2803d04f201a40918b690cdd00be01881c706b200ba019c0ef216a06e4a598205047500be01895210be6000c30b80190916010401c92f7038e4a5c019802f0d6e06e479994d30cde1ddc0918b68806700c4a9085f30006185c00c848b0082002c97b81c70d8210ac37e808f0bf6082427d835b1ab628047d88eb3049a022c3398a62803300c4a44803900164bdc0e385f308364a5ca9080030c2e1b0430a804b006e174c019842b0032082454386bd07c600ec6ad8a0100922a2c13187728077185421580ef051a170c01d80d105324fe47cc944a806703bc5fc803300bd006600185f300621b0430b86150096131421d80410072002c0e39297043e006401d835901fe04cc05a8c1916d2012201dc61501de0a342e180d127f248ac23194bd23d1006630a85f30d8210ac00180310836548402580370ba610ec0208039001603bc97b81c7252e00643a8803b00da0f2c05a944b09f62abc507875e807719d430b861523d23fdc27d86ed01a219bc1ad846700750066360800300625484262800b0c2e087c240801919aa1254a2190a30496306406c90b514d202fc02d80791d81016e0878e908097085c02540418be600c420d95210082000a025c3f7085500e601885f3083654840018039008311d401b40398016000c30b8031007206e411893d7033e17cc20d81790142029404b92f7252e5484020800b0006185c2c780310be65484360807900b6122c02586150855016e1b88f6e8097106ca9086170d82122c1f98019092e00dc131804b03da2832020c6170b1e01047f38eb11fdd010630b804108161ad42fe807d0ba6549c40588090f261e9c68c95411a4900e62f98031083605ec00186170072188c87940398be600c420d817b05820a3415c8b390006185c00582bf2a4239fc4dd90b5073e04dc36084c925ee071c14f821f288e08f410480390dfa05ec0bc8037284211d4443806b00b63e0403c8f9280d73ef403c8fa080b71d9c134818b1e8d00e604b84fb006e174c23a835b141e2002005c5f30062106ca9080030c2e1aa4308800b0fba15ac1bd83cf250e51eca2b8393175d002e30886a900624bdc2f9841b2a42000c30b86c100b6498c005899b03ae08ec0fc8a36801700c42f986c10006185ca9092f7001615f402d81c509f61aa420d81c70b864b2c24b8039030e05e411d819f006e11d429187e70fc61fcc86e87d523e22a1c68c8c81000e2e4a01cc003001600c436086a90b86131424b952125960f043cf85f30c2e4bdc077805b0836071c94b821f00ea01b41528077047600fc01b806b02fa0ad401c406b88ea15f427d86110d5246ac09983e103b601ac3ec84d3150d01ae23a808700d634249238d24810f185c03e40778062548436086a90b86125c14685f300064bdc005857d09f6184420d81c7012e05ec1608037010e174c23a90e907be10445438a9515524dbc3d440758d52016491f80a5070600fc254405b8d5203bc6a38f3303ee016487980e1007e016c2e192cb25ca48fa02dd4d3070100f615a8e7f00ea05f2019c777266e00fa005c6110d5217cc018841b2a42000c30b86c10066002c3ee856b079e0dec943947b28ae2eba005c00b007a0aec15c83810cea05ec159403da89e34b411e400b85ba002a019c5f300624a5c001861708364fe430886a90aaa4bdc0e395210d8206e40d8899b0b8600cc17482dd1b861ddc0bb80390b02025418e8d8718b207840238a1719760dbc3e388131edd00e601887770be6106c0bb817b0c221aa4a9080030c2e03cc1c18037247e158c23a83d9160d00ce30887dd0726517a018c0030c2e00c409a803300721aa4308803d172e50a4a1393f901664454161857f0fb900f62f98031006600e4308844b0c320c3409a8215053a05d400186170d8200f427d8df9029e05740b6817317c6090c12d831d03fa) (ReplayFast.packedGroup 6 0x13e2027c023001e020c9b383711eed008e071935f215e03ca007c009001e1c0c0ba8516801f003c31d80830046015c02783711ea9013e041863b001e008c027405786da0dbc7a4404f9ada3d22011c00f0c5e18ec313800901060a3c01181cb0e060be423486c702e20c8c0b7834105321ebc01f817b009e2d1c09d402380121c0c041800f039618bc31d828f01de1b1c3c392c724ce17043d78023183239fc246843b0132013e7f68e89044e0442011c0090e064b1c007828f0c76020c0e587870d8e03bc93385c102fa1ebc16081ff0c5e18d4027806d090a008c95c925f01663fb4815836b1ee9013e18481ff0c5e18d4004828f0d8e0164070821907a24ae2007c62f0c6a189c004828f01de1c0c36b8177001e0af2004c009009e01cc373816100ad01ce6da804f801201cc373863b001a03bc60f808309f2013a039c00d01de307c041875280af00243558057051e183400686c7290e44cc2dc80f51c4a17dc1ec82531832063c0be405780121aac147871b022e4d7a015ca3b0b5a2a7a004c6c701de0a3c203800901d61294898816f02c618bc272801e8013003436380ef051e101c18d8c1f09f200242dc85e90bc618bc319862d22664eec08284a9005601cc07b805704a501ce0de876880af0034042828f03fe03dc64f809a801300240778c1f001a13e40418dcb00ae44c431d80c680af00240778c1f001a1b1c147840709f2372c18d860d010614548fd848509061144070801f0e66086c07a8d2d0156015c31a86ed0a9602dc4f080cf0451015e30680570c7d002636380ef051e101c306800d183e1e3c15d80fb09520e140128383003e1ccc07a80ab001213e40398d8926be0602004c09702722e3c8f6944b09f201cc19189a3001101ce18f81690b25018e14780ef0e66027c0d8873f29110166313862f0ae6172c31a80ef0e061b5c32f8073090601640768063033a06bc110407389c21234049914700e605c401592b9058103de0b480f9102d018e07b806301f307fc15e40f5851e0394073950281e7045c3c740238056008c0ca83fd0b95020e147808319860af2076c1f903ea0aea073c203116d0386183830900b1037e85a81a7250d036e34b849b0b52541a06cc2f90f1e301a06bc6ed2546089206ad55b14bd000626f8ded0001033e17e91a0819748a490c8cb900da2e2200fc6c3003d032616c835e818b031407f40c38a2e41a2060c26104ca436205fc56b28ea159205ec4db00b902e69bf8b590c8902ce07782d91b85026604c80b8814b2b3c06f403789ee00da050c67d1981025e2e382ae812b1744419408f853a1972045c14b0269021e35e861a81030b344ed4075859601d203fca1b1b2201de19b800313cd0116097804480eb3ecc1658f0b059e3ffa022c0f1008a033c21c406b86ee0ef41c8405f8c2a15e201ac5cf0e8d005640f80811039002e2688539001600d400a8517014d016e23f860f0bce09dc8eb40159506017c00a84d1060a002c02d91d080bf134428c8305001614e400184f714622b1c02f83011f36070c80a405f946206944fd405b8fb620e402f805b026a0ce45a1405b8aee14ba025c6bd05c500d6035805b0016012c38187e9026a00d2025c707009501ae02d8bcb00162d5460b813515e2097c185405b80b60cac0358af10e0e08d2035c32b182d016e1978003062a164200ac4d100d6005463b833317d900565f6801509a2022a00ac135001701d402d868b00ee126c1c7800b010e0054256821500060e3c2ec83e3093615b434585290d7a1f0c3de87950fe61eaca70913f106a346497185b30bd23f1c0cf8097029e08ec9108f9504fa19a414a872721aa159403f856f0d4e315a03fd2391a9d005602d80870006005401ac3391929005601a87bd0016005429f805b0d160ccc4db80a0806b025402d800b010e005404783e3227e14fc0d0853d006a0a0410f868b0a521af424d90f51f8e1c9c0a88153014a02cc25d837900fe12b43e187ab25c60ccc065941713ba1c2a059c0a500b6002c0438015011e44fc7e3815302a20a0434585290d7a126c39390f507c614fc0d0853d006a087c03f84ad078e1f0c3d592e30666032ca0b89dd0e5e1e443888379087e155c1d640a58006021a050c4d100d5025602d84d1066601aa00ac05b010e0054047c0030666332a00ac4d1011e0054035c06b1a01023e199805a810f016c047808716260cc46364087811e021c490408f94e6016c268808701172c8401f833d1a01021e005805b010e0054248849b0d1614a435e82ad054212d43de8727168215c434e87c715f5021e02d8079834a0052005c00b00ef016c3d280030672332a005c05b001601d434583e308ea032203ac05b09a201ac03b400b80b6002c03a80778672340203ac00b09a201ae01f89208017275c035895512b2126c02d868b0016332c2eb93ab24d22fdc0f7916b241a20d40d1838d0fc61e5428f84b1019e04348c5400b92aa256424d868b00062c4c2ed81a519d6002c3f687f50fee0e341c5913f0e321f043b78c2509a612c42d783e9021a042c290851f019e11ec8c587b90f6e1c44396828303224d340f2822a80d7126c02d806b00062c4c67587ed0fe62094664868b0a521af42ce8cc10f8e30ca035cccb09361a2c9348bf7106a1e543cd84b105561924664405fa4d2307202dcbed17b6)) (q (ReplayFast.packedGroup 6 0x2cd2009c0390026014c01f90a7007a00e4556405380fe17ac01c8c87178a4a5c021c03d150d004e34780391a62307c009401b8036016402e80430072000c51683371661010e9ee86a100a648143ed86e100860d942cf405d8036016402e93dd00a50176282805d0126032402e8039150d01761ff807f0d1e17ac28280030072036c6cc8b1717fe210403b915f17f9016600d868f0bd61a84282952100a6016402e867f162e1f941b1405d8a0a00e401f8a87093e47c41f187db24761b843038afc80b3006ca9080530bd64a5c14f868f0db200e4383804315521264350850518c6021c39a911b0f7a45341a6834b098e17fc0308ba5071223aa021c0030072016200dc0030072006c021805d0176016601f80588177548402986a10a0a482c3de879520f61f9436f83650a4101765598043aa42014c001805d008627ca02ec6a10a0a1aec01c867d000a2a1c24f91f10176318c3ed881d0c8e1b82002c67d0932482c1f880050f8209f402e40898cfa024c1478499241600143e0805d833e209c3a740438d42548402980390086024c24c80cb1545010e021867f065a31ca021c03900860cb464040438a0a1f7c350849f009e02ec6318087097e13040218c7312ee06240c5881d0111006e00d8a2d0a0a000c06680e10fbe0354001803900ba2b92070c67d13e60cb45e340d58036033406a800315c20cb45e040d5893e1a842828c63010e1ef446d40cd945a1a8436c80930932033402984f703a2061c05d80391449033601c8a25019725ac39a83690175006e195801a8193127c8f887db1a1e1b8200dc01b007200fc03f8c74810f1f2c3e687d510821fc42d3860080371a8428286d900721b0424c868d010e014c2f884f7018e167c00d8c63030e11a43de927707122cdc216915329ae144c26280cc818f00e405c40878d42141401c80b90d1a0f8c04382a31a6901ce039871c81131934145951f0d660474008874c810b1954356860b29e2129405f877510d101de34785eb019101661878b1e807302140018175038213d406a8059007203bca6a95210d9e122c50b80772522413203bcb1504e9004e0098abe80b301dc07790fd00b200e40ba84f508364b1c24785e5011212042718e03098a122c50b8f27027e40ca044c175140101de0ba8089068a01dc50d4089942601fc4fe40598112141c0ba8058811305d402c8089068215f40ba8039256e122c27a9169098a3634a098147039a09245004089868213d420d85b30b6e33da01cc4f5010a05d4063808900721bfc0658bc318fa31ec6389521091e29943c18c7881971bfc50d8a5b14b25484247869b1b02173452a4089818e05d40428a1b018e05d4a9080890836179452c8a5f1b322942063c175065a031c065841b0bca548400189f513f627a46cc8d9681970cb4042800313c5031e001808507ea144401c9227292a13ac37f89e30cce19d400184c52a42123c0658d8d22ca031a065d5210c2a000c22e881711e614340658af8810b021403f8abf09ea372437f80d4804f009c0f8408580fe021206ac1750006035403f83370f410356963817500060702067c0ef1459032646f855f24a1005627e8014817b1af416b408980a631b203fc0bd060201fc06484f5019e022401e91348113022454640cf819213d403f8003017a0c04135861700fa44d2064c07f06024064064807f000602f418086ff098a0b447e640c980fe000c05e830104e6022637f913480ff02f414f830d0d56500485580030efe032403f949b0dfe18343f5918705ba0d5404480cf091a13dc83040cf840e50048c385e5061a42ac360865308a6475c3bd894b28be0e5c40882b680ff000c14f830d017a0cac19b807f13da05d403e929281930a7c3bf80bd061a1aaca00800327c20b448c38feb26ce13d4a9a807d0656293a05ec301000602f419b832b13ce05d44f8896b13d902f6001833713f502e6001833713e102de0018272815709cc168936681370e7ca2980b8813309cc3489366812f2d4c5f0852d17a5024e0ba803e80bb0cdc46b4027804e0084081805c811335545ab85e5003d02160098ac501122b1c042875b1539022604980890c2e004c384809d158a0cec4fb832f14b6022c37992648127004c5628339145902265378013158a185c384809d09f6022453784750c2e004c384809d0a22122c743408995524a145474013800627dc196808914de21cc43a8a5b02ea2aa4509801309fa2a72044c00309ee27dc30b8b44810b1a145474083852252240d882bb03f21da2039c2f906de35ea033c16900cd01b624f874880cf0a3c38d406395820cec4fa40599a1e0352027c67f0d2e1404043849b12d609f463182f9057a1ef4a97402380ce3472004c2bb040e1da2000c04f051e00240118b5722664ed43639061123a0004614404f80460a3c004864528124d5415e4023898a418401193b5009e003427c817100af0a3c89e80ef0d8e0c8c8998f9502de172405e86f1080d013e0048023051e4ed407786c7069205c419191331f2a03242dc85c9043602f40444023851e0af4073800901de008c306880f009e0c4473f94ef0eda17a4031863d21661652027c28f057a039ca4394ef0621008e14782c1004608cc0be4023898a00241d7891c80130a3c36380830012003c9da8023009e039407380f50a6244cc0e584e10832) (ReplayFast.packedGroup 6 0x3c6c681e100ca010a007c07f001e0324186807280130014018806d02b2057435586a9008e00246de941302da077403a40098d561aa43338669061a39fc86983b7279645842dc85bf0b9200b403f8387001e190415b85490011011e002806d0d5609cca77909b29a645bc0648d8d008e05c406c406d8cd20c8a018c6ab25f2049c9d0806f00d209c46de400580621b9437886a90cd249cc03680430a2a0014055406d8de2131437286ab1b6a0c34603901280631b9437886ab0d52199c33493cb064644dc0ef808100624182032c5c90b721aa4069808d0b6a10ca00ec01d0dca1bc4355866901c201b497c8127226e01bc03483292a060192036c0e101b6007437286f100361aac3548669010242b415d80a51c36385c030805b00da0122070c01d0dca1bc4355830d183242bc932800100c5036e00e86e50de21aac6da830d014a026c800401d803a1b9c8b6801b0cce140c27e807915a6016a00ec061036a006c35586a900a6016c29586bd093e13f43a480490336007404d8fb4803701f400d83391445006e06d876d0d561aa400d40db867627ba04acf1720ba12f481f404d809a0cec1978b13290e31b2049c095157e024c65a8cad07320a1a049cabf0d364a7c4178865227e0e649028d2280c7024c21840038006018a06ac0030a1d033e00183cc819b000c24e40cb80063642064c00308b5031e0018ad68177000c27440b98006154205bc003248102b60018d84814b000c5dd409b800648c204cc00329f5024e0018b3c811f000c43e4089800621e2043c0030e0501fe001870880fb000c54f407980062a0203bc003142901ae0018a4680c3000c562405b80062aaa02cc003152101560018a5c80a7000c55e404d8006332a024c003145d010e00184f8807f000c538403d800627e201cc003156900de3568dc302720d74868402b80062b02011c00306762b1200ec00329cd006e001802b153900660ae92208017000c56440058bce183c8eb805500b5000e00c800b000a000c01c8b2300462c9c00e8ae32a42299458c801b16510076002800b00060072011c00b0006001400c86ff276a2b8c00ec07f165100660028003001600e45918019165201fc571804f163100660058003000a2caa005c00b000a00e401f832d18e1002e00595210f8a0014005952100fe288a005c005001600e454a400b803a006400580050072008c1ab9295007a2a72011c4c500721ebc28b839c8017002c0028735069a282200ec01d00160014011832d18fd008e6878734803b002c0028a9d00fe010c2598a228033006400e84b30046002c2f08005006e290c23a8c3d07f2310201bc019003a12cc011800b07c61af4002800304e6178401c80a526ce01f45c6820b1a290076011800b0bc2006400e83e30d7a001468b8c4304162e42011c00b003200740028023006e12cc021832d18f9010e00d832d18f500de0028da518fd008e077849b000a0a3c011803725e23e54383899d1a3a310c9289575188d00de011814f1f8e1f5c3cd8d1d2a9a310a011c28f01de00e485980230bd6023c62e402381de0a3c8598611000600e436080231f2a267462e87dd011e1ddc08a8589251e30641d24023851e03bc859803902b2317200ec735009e326a00cc00b0936000c00e85012a0e1f6c422801900fe01e466c8a3f22be012455f807718a5006600e800b145a140439a80190f5a036c5db401d800a00e419b854d061a28b401e82232269006e23a803915ea00f4074400b94ca001600d8005003a008c01b800b00a601fc27e800300862c7c3d68b1080870cdc00e400b806e0a7c0058004806f01fc001833713e645e45a040238036001401192050fb21e8c01b80030cee0ffc00e8337167e240c5088ad88047006c00e8037004601fc0028cc900b2350a011c07f0d1e008c664870723e9008e03f8005157e11d401140378036001400e807f053e13f42628abf015a00dc82e90610dda40a405b8feb009a0d9c122401d808628b400d80050086033c00e84fd0006018460f84c500d62afc05680371622417419686ed284a31a2035c01b000a007402180cf00c2307c0018abf015a0bea030c04300362b1a021c01d00360014021806101de01ac90287d70f2a1f343cd805d010e307c5464087807200fc0018d5680bb1a6c02e406b803629cc0778c1f14d9018600e8a1d00361a6c00292050fae1e543e6879b1442017633f954d11b5010e0028617015a00dc5318039098a418401e8706803b4f74a908a272a4213dc2f883ff0036001424f84fd0006010c3da869b0cfa08fc12385cd104a207c40e83890f461efc3dd933109820ef41bb801d07561e7439e8759023e4bec035401d8cfa00745a7846922a62b7a02cd5210015010ea90801b000a002c8fc86ff2a4228aa009c69b0f9e209466984be800b000c01c8013000a17c427b9521018e2fec5728c050f6a010c5ff80538dfe47e2021c2670d3608fc123857b0b9a20945ef83890f46374c8a94005807202e40298013000a000c01c80431a4a2cc46578abf08ea2a1c90592470f86169c3d1907480871c1c01c8042800b00e437f8cb11a523014698869b01122a1c64386bf0009014e00980030072031c02993b501362fec5e88a87098a154a029c03900060262009c01300a6000c01c832d1661014e85380390086004c0018039065a))) (q (q (ReplayFast.packedGroup 6 0x3442004c07d00c2002402d800d007e481413d87d70f2a1f343cd805d00b1003600d800d0132006403082c50012145403e805b07fe11fc00e86ed0036006403e80610d36185c16280090a2a10ec27d800d00aa016c044808f00b2131433f832b002a5324812804905f223444e1811b25b90076604856d00b20054a94401b801a033200cc059001a015400c80ef00390066361800900b6003403080cd0d56006c00c84c51c890066361800d019a1aac004805b00c2006c011805500ee083c00c8053005e003c016869b00f900be01784c500864172017c6c323ba14d43c680a6805b19fc24d8ce723ca182402583890fae23ac3cd80390a761aba00cc00900b6018400680cd0d861aac00d802300aa01dc107849b0d32180c00c803f005a029c01c800f014248748f2402d8bce1a6424d815f0ffa00b400791e50a4e1f5a016c6c30c9614d41738cf88037015403b820f093613fc3e3800f0a561a6430180cb01de006401f85e70a6a21ec0538cf902be0e842b6855a80330ec401c85e307c60ffc24d86bd017a057c13e82810b62101c02485e10ea200f2006c00900b6009400d806b00320124006803f00b2002402d90f50fae00a63cd954d00c1006e00c8049001a00fc14780590006002402d860d03d20d5c03084fb0036434c87a807d01da08649be81d8804f016c012c4fd00f9006600c8357052a49cc067402388d22bd45a3803f08fe003a00cc0610602016414f800900b6126c35e806b061a382c3a4400980320184306800903d222ec24085110092003c03e927d210200fc6d58826801301f400c806100b219fc0358a05103a1264262800900c201ac34e82ff00920c3413f8e0e80330084011805900fa183400c85410bce015436180770132018426280cd00521aac2408025042e3444898803d001e13ec26d80a304ba18249a48085004d00a6011807d0c1a00642a085e7098a033435584811a2244c425284a7001e136c0168199017e20ac013c3d700a5008e30680190a821314066802109020a3425284a703e200f403b809904ba008c4e5821d0332034437684f328c6205c6c6863b1fd5008e306854101220fbc2f384f30146320ca31863b01ae3f5a010c055003b0cac024401980fa015400c800f0a220fd406686ab065601240778481094a007405c401980c200fc235850300b2033428f803b0d561f94a788052801f000403c400982c2015c0bf40018012000400780870086008a007c019001e002419d89f713e24a7c417890b13dd00660078001067627a2007c001001e0ce410a801900420c940a78a1d001e000c05b84fb067228b433d800923fa20bc89f91ad1449008600c800f0c32301c00780190042488413e83410672000450e8339001e186450c8339145a19ec8fe88350f361e0434e82d528ce55340e2856d0fba2d3419c8a2880430ce400c814f004e008424f8a2280430ce4516867b00020082013c00f067200645168619000200243808bb5253e20d43cd954d150d008644b8a1c8033003c30c829d00060004004828f0a66521c9328083029e1d0c04f804305be0082000c00f004e0a3c01482150bea0a7404587ef003245142de81b7036200b400080030b5614cc1bf93c2800308543f781b7011616f48a292650bea1db4a4386c7010e55443cf916f0002351c13c80e52786496c4738171016500a600780270052003403f80aa8053009c0438009001e00a400092910f5e145c832402980120cec4f88029067627ec280804f0eba2c72014c33b13ed009e0078339067604d44f140238f5e030a010c00f24ca1db40018533092e00140048c5b25ca31740138021147e1314341802320c21bb404a40239872225c5324021801200840118a65124e225c3418ce0804f022c0548436804734146838b870bda340a010c00900422a8c5538a0b0bda2a92010d3f30fb620e49348ab106ea2a22004c00f020e0ce40108a1d00420ce4510800f02c2002491082950042008c19c854d247220dc3d18685001e0024645802102fe05840b784dd09b6041c19c83190de61ccc87c8a2b1792025c20a88291695002600480218046003c0bf8161020e0cec077948700ae01340208b21165600845a04023801e0584083833b0046521c0138a6314ca00cc588402782fe05840b784fb255a0d0426d85330d2a1b7c41f8715290e177491c8da3163d008e19c833b13c61b64007816102a9008691c907d106a0a244f9400f86760cbc4f3832f14b60cbc0108a4b253e20d43cd87950cf62fbc5028a4f14a228cc146800e80430cbc0108023149e00bc5284023865e296a010cbef025a0cbc6f28a4f14a62954528935d188a0e241ea401f8cfa15c4169401d8bd21b0c013801e80370a3436180ef125a0b6c17b400fa9c60424a64400986760ce44f1400580fe4a4a001c003000a1aac4f286ab067601aa002c4c50006006c355866924e64d6c37886e720ca13f451e4003898a001400e801b0d561aa4334800324e648849ad86ef0dce022c04e875700ce1db400080931571000e00486e7000a1aac007809d05fe000c8098c19215e0004186400f804627da004c0050d561aa433480090df601fc0078127025244dc03880690052008419480b5076a17246a5400f8d561aa4334800f282655140ee832302da01d2007c009000a1bec0da86ab0cd20c849e5832302b2) (ReplayFast.packedGroup 4 0xa5403086970e2e071417982f92992016200ec01b10821e6c03e80612102012200dc00900c21a5c00d80190db5006e004850500f900663038076802f016403580170052210200bc00906961a8c83880768017524c00540158c2e02ea009cc0900150036137800b800200aa004c0030015001e000803c800b0e9c87080588007002405680030f4600ac03b85fd00c200149c48038800b0024056807f26ce018c00190dd005601dc2fe85ef000a15b405d87dd0c2245cc0f581c506820374003825500aa082496c91ed04850016004807f00c6000c3d18077005626bc2e9803f000a000c3d18009015a00ac2cd807f26ce351c03087fd0c2a18448ae800f00a645ec12784411d950016045812d0041000e41280090056000c02a832b009201640668481092e018403f83b30cfe027402984fb002601f2001c00900560034237800f08ea00fc02f800500061314004802b018e09cc04d8fd680070054004800500d600ac006846f001e11d401f805f007a031c001831508d21f6403b8089011e018c13980cf0dda01248ee90170a66034c02d80590df219b424b8e79259247b477f84d300f63e9407883e701610056004802b001a11bc007800309f601fc8b3400d802e13ec006802500b605840b7400d802e009c00480cd0d5601f4281800f00fe)) (q (ReplayFast.packedGroup 3 0x144848884108e61f343cd92a1299254a40f98044800701f400480610d2e005c00180590a0a180442087cd0f364284a9483a10ada52c400a80870025001e00e801b10821e6c03e8061002e000c003800d00920164a6482f9006d003600d801d00aa20fc3c2800905020d4c03b400790821e6c0308053000e0054a948058800f002402a8061003e00e400b832b065a001c024828d242604c43cf800d01bd0076001801d02c2021c2628f2a803b01f400e800900a617fc3fc805a803b01f40048505002e0a54363801b10821e6c03e800900c21a5c00e879f018a0084003876d0072016401a800a8043005c03b80090d5a) (q (ReplayFast.packedGroup 2 0xb1404780890006003c06a910d1086210486e87b30f461f343cd800500a6016424c950521c25324a94800b01e20e841d1917d107a15b42b4874d00ee07140608011015e11c42268256800b002403e8003001e443442087cd01aa00140304003800e01f400480610d2e005c1628089000600fc02c85050c02) (ReplayFast.packedGroup 0 0x2002400c800700fa00240308697002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29485 : (runProg 6 (evenMask 217) (s29485,get4 s29485 0) p29485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h44 h46 h48 h64 h78 h79 h87 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29485 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R Z7704 u64 64),(R u1 Z4 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z4923 u15 15) u79 79) u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1925,(R Z5394 u124 124),Z1925,Z1925⟩,⟨(R u53 Z2818 53),(R Z6490 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4118 u15 15) u79 79),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u57 Z1242 57),(R (R Z5010 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2060,Z5560,Z2060,Z2060⟩,⟨(R u57 Z2950 57),(R Z6859 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4346,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1407 32),Z5113,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u48 Z2404 48),(R Z5788 u106 106),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7242,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4576 u106 106),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1698 65),(R (R (R Z5268 u87 87) u106 106) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2681,Z6114,Z2681,Z2681⟩,⟨Z3575,Z7506,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R Z7778 u46 46),(R u65 Z28 65)⟩,⟨(R u30 Z1081 30),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1961,(R Z5421 u106 106),Z1961,Z1961⟩,⟨(R Z2884 u64 64),(R Z6581 u44 44),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z262 78),Z4186,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u30 Z1293 30),(R (R (R Z5028 u15 15) u79 79) u107 107),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u57 Z2100 57),(R Z5664 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3011 57),(R Z6967 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z522,Z4390,Z522,Z522⟩,⟨(R Z1495 u94 94),(R Z5156 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),Z5823,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3352,(R Z7292 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z873,Z4632,Z873,Z873⟩,⟨Z1765,(R Z5302 u87 87),Z1765,Z1765⟩,⟨(R u53 Z2725 53),Z6206,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3647,Z7572,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R Z7824 u44 44),Z88⟩,⟨(R Z1126 u94 94),(R (R Z4961 u15 15) u79 79),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1984,(R (R Z5478 u107 107) u124 124),Z1984,Z1984⟩,⟨Z2908,(R (R Z6673 u44 44) u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z339 4),(R Z4248 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1339 u94 94),(R (R Z5052 u15 15) u79 79),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2212 u44 44),Z5701,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7029 u44 44),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4482,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1553,(R Z5191 u124 124),Z1553,Z1553⟩,⟨Z2581,(R Z5860 u124 124),Z2581,Z2581⟩,⟨Z3417,(R Z7422 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z915,(R Z4700 u124 124),Z915,Z915⟩,⟨(R u4 Z1828 4),(R Z5330 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),(R Z6330 u44 44),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3710,(R Z7624 u44 44),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R (R (R Z7845 u44 44) u46 46) u64 64),(R u68 Z164 68)⟩,⟨Z1189,(R (R Z4991 u15 15) u79 79),Z1189,Z1189⟩,⟨Z2026,Z5524,Z2026,Z2026⟩,⟨(R u121 Z2933 121),Z6781,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4293,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1374,(R Z5078 u106 106),Z1374,Z1374⟩,⟨Z2330,(R (R Z5755 u106 106) u107 107),Z2330,Z2330⟩,⟨(R Z3235 u64 64),(R Z7127 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4524,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R (R Z5219 u87 87) u124 124),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2649,Z5986,Z2649,Z2649⟩,⟨Z3495,(R Z7456 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z970,(R (R (R Z4904 u15 15) u79 79) u87 87),Z970,Z970⟩,⟨(R u53 Z1874 53),Z5367,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),Z6406,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3758,(R Z7672 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3827,(R Z7719 u46 46),(R u1 Z12 1)⟩,⟨Z1023,(R (R (R (R Z4928 u15 15) u79 79) u87 87) u107 107),Z1023,Z1023⟩,⟨Z1940,Z5404,Z1940,Z1940⟩,⟨(R u53 Z2822 53),Z6510,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4126,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1251 57),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2072,Z5572,Z2072,Z2072⟩,⟨(R u57 Z2954 57),(R Z6875 u44 44),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z440,(R Z4358 u124 124),Z440,Z440⟩,⟨Z1423,Z5130,Z1423,Z1423⟩,⟨Z2412,(R (R Z5793 u107 107) u124 124),Z2412,Z2412⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7259,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z4592 u107 107),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1712,(R (R Z5279 u87 87) u107 107),Z1712,Z1712⟩,⟨Z2696,Z6134,Z2696,Z2696⟩,⟨Z3596,Z7510,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R (R Z7787 u44 44) u46 46),(R u65 Z32 65)⟩,⟨(R u30 Z1093 30),(R (R Z4947 u15 15) u79 79),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1966,Z5430,Z1966,Z1966⟩,⟨Z2894,Z6606,Z2894,Z2894⟩⟩,⟨⟨(R u78 Z274 78),(R Z4196 u87 87),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u30 Z1300 30),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5681,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 Z3036 121),(R Z6977 u44 44),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4406,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1499,(R (R Z5162 u107 107) u124 124),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5827,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3359,(R Z7389 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z887,Z4673,Z887,Z887⟩,⟨Z1787,(R Z5309 u87 87),Z1787,Z1787⟩,⟨(R u53 Z2729 53),Z6250,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3674,Z7582,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3950,(R Z7831 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1132,(R (R Z4965 u15 15) u79 79),Z1132,Z1132⟩,⟨Z1998,(R Z5485 u124 124),Z1998,Z1998⟩,⟨(R u57 Z2914 57),(R Z6682 u44 44),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4258,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1344,(R (R Z5056 u15 15) u79 79),Z1344,Z1344⟩,⟨(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),(R Z5706 u124 124),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124)⟩,⟨Z3158,(R Z7035 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z590 68),Z4493,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1558 32),(R Z5196 u87 87),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2602,Z5865,Z2602,Z2602⟩,⟨Z3424,(R Z7429 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z932,Z4706,Z932,Z932⟩,⟨(R u68 Z1848 68),Z5338,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),(R Z6346 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3716,Z7636,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4098 u15 15) u79 79),(R (R Z7850 u46 46) u64 64),(R u68 Z168 68)⟩,⟨(R u32 Z1202 32),(R (R Z4996 u15 15) u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2030,(R Z5529 u124 124),Z2030,Z2030⟩,⟨(R u121 Z2938 121),Z6798,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z387,Z4300,Z387,Z387⟩,⟨Z1384,Z5083,Z1384,Z1384⟩,⟨Z2344,(R (R Z5765 u106 106) u124 124),Z2344,Z2344⟩,⟨Z3245,(R Z7165 u44 44),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z679 78),(R Z4544 u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1612 32),(R (R Z5226 u87 87) u107 107),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2663,(R Z6010 u44 44),Z2663,Z2663⟩,⟨Z3503,(R Z7469 u44 44),Z3503,Z3503⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4909 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1891 53),(R Z5376 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2783 117),Z6422,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3762,(R Z7677 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3831,(R Z7724 u44 44),(R u1 Z16 1)⟩,⟨(R u53 Z1039 53),(R (R (R Z4933 u15 15) u79 79) u87 87),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1948 u46 46),(R Z5409 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2843 117),(R Z6517 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4148,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2080 u112 112),Z5577,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2979 121),Z6934,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4368,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5135 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2441,(R Z5803 u107 107),Z2441,Z2441⟩,⟨Z3321,(R Z7273 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z833,(R (R Z4610 u107 107) u124 124),Z833,Z833⟩,⟨Z1734,(R (R Z5284 u87 87) u107 107),Z1734,Z1734⟩,⟨(R Z2714 u124 124),(R Z6150 u44 44),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3620,(R Z7551 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3874,(R Z7791 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1108,(R (R Z4951 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1972,(R Z5451 u124 124),Z1972,Z1972⟩,⟨Z2900,(R Z6626 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4214 u87 87) u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1317,(R (R Z5043 u15 15) u79 79),Z1317,Z1317⟩,⟨(R (R Z2159 u44 44) u46 46),Z5686,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3074 u64 64),(R Z6991 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4414,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u30 Z1505 30),(R Z5169 u124 124),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5836 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3376,Z7408,Z3376,Z3376⟩⟩,⟨⟨Z895,Z4680,Z895,Z895⟩,⟨(R Z1813 u107 107),Z5315,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2736 53),Z6298,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3680,Z7599,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4058 u15 15) u79 79),(R Z7835 u44 44),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1141,(R (R (R Z4970 u15 15) u79 79) u107 107),Z1141,Z1141⟩,⟨Z2005,Z5498,Z2005,Z2005⟩,⟨(R u57 Z2921 57),(R Z6706 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4274 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1358,(R Z5065 u87 87),Z1358,Z1358⟩,⟨Z2295,Z5728,Z2295,Z2295⟩,⟨(R Z3206 u94 94),(R Z7077 u44 44),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z618,(R Z4502 u124 124),Z618,Z618⟩,⟨Z1566,(R Z5200 u87 87),Z1566,Z1566⟩,⟨Z2610,(R Z5869 u124 124),Z2610,Z2610⟩,⟨Z3441,Z7435,Z3441,Z3441⟩⟩,⟨⟨Z942,Z4720,Z942,Z942⟩,⟨(R u68 Z1857 68),Z5355,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),Z6370,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3722,Z7640,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4108 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5000 u15 15) u79 79),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2040,(R (R Z5542 u106 106) u107 107),Z2040,Z2040⟩,⟨(R u121 Z2942 121),Z6818,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4308,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,Z5087,Z1390,Z1390⟩,⟨Z2382,(R (R Z5776 u106 106) u124 124),Z2382,Z2382⟩,⟨Z3256,(R Z7201 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4554 u106 106) u107 107),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R (R Z5232 u87 87) u124 124),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2668,Z6050,Z2668,Z2668⟩,⟨Z3536,(R Z7478 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4913 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),(R Z5384 u107 107),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),Z6442,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3778,(R (R Z7681 u44 44) u64 64),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3840,(R (R Z7729 u46 46) u64 64),(R u65 Z24 65)⟩,⟨(R u117 Z1067 117),(R (R Z4937 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1952,(R Z5415 u124 124),Z1952,Z1952⟩,⟨Z2878,(R Z6530 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z249 u14 14),Z4172,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1277 121),(R (R (R Z5024 u15 15) u79 79) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),Z5657,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3001 57),(R Z6945 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4382 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1473,(R (R Z5148 u106 106) u107 107),Z1473,Z1473⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z5812 u107 107),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3337,(R Z7284 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),(R Z4620 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R Z5291 u87 87),Z1761,Z1761⟩,⟨(R Z2718 u124 124),Z6178,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3637,(R (R Z7560 u44 44) u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3878,(R Z7810 u44 44),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1121,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1121,Z1121⟩,⟨Z1976,(R Z5473 u107 107),Z1976,Z1976⟩,⟨Z2904,(R Z6650 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4236 u87 87),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R Z1335 u94 94),(R (R Z5047 u15 15) u79 79),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2204,Z5697,Z2204,Z2204⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7022 u44 44),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4474 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5182,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2560,Z5856,Z2560,Z2560⟩,⟨Z3386,(R Z7418 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z908,Z4692,Z908,Z908⟩,⟨(R Z1817 u107 107),Z5323,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2741 117),Z6314,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3691,(R Z7611 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4076 u15 15) u79 79),(R Z7841 u64 64),(R u68 Z160 68)⟩,⟨Z1153,(R (R Z4975 u15 15) u79 79),Z1153,Z1153⟩,⟨Z2014,(R Z5506 u124 124),Z2014,Z2014⟩,⟨(R u57 Z2929 57),Z6725,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4284,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1368,(R Z5072 u87 87),Z1368,Z1368⟩,⟨(R Z2320 u46 46),Z5746,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3211,(R Z7090 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z631 78),Z4511,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5210 u87 87),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2623,Z5970,Z2623,Z2623⟩,⟨Z3477,Z7441,Z3477,Z3477⟩⟩,⟨⟨(R Z966 u87 87),(R Z4728 u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1863 68),(R Z5360 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),(R Z6386 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3738,(R Z7656 u46 46),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4113 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5006 u15 15) u79 79),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u48 Z2050 48),(R Z5553 u107 107),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,Z6826,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z421 65),Z4324,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,Z5098,Z1394,Z1394⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5782 u106 106),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3260,(R Z7222 u44 44),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z693 78),(R Z4566 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1680,(R Z5257 u87 87),Z1680,Z1680⟩,⟨Z2675,(R Z6082 u44 44),Z2675,Z2675⟩,⟨Z3550,(R (R Z7485 u46 46) u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4919 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1914 117),(R Z5389 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2808 53),Z6462,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3784,Z7698,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R Z7708 u46 46),(R u1 Z5 1)⟩,⟨(R u68 Z1013 68),(R (R (R Z4925 u15 15) u79 79) u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1928,Z5395,Z1928,Z1928⟩,⟨(R u53 Z2819 53),Z6498,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4120 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1244 57),(R (R Z5011 u15 15) u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2062,Z5562,Z2062,Z2062⟩,⟨(R u57 Z2951 57),(R Z6868 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4349,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1412 32),Z5114,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u48 Z2406 48),(R Z5790 u107 107),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7244 u46 46),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4580 u106 106) u124 124),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1700 65),(R (R Z5275 u87 87) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2683,Z6118,Z2683,Z2683⟩,⟨Z3577,(R Z7507 u44 44),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R Z7781 u64 64),(R u65 Z29 65)⟩,⟨(R u30 Z1087 30),(R (R (R Z4943 u15 15) u79 79) u107 107),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1962,Z5425,Z1962,Z1962⟩,⟨(R Z2885 u64 64),(R Z6582 u44 44),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z263 78),Z4188,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u30 Z1294 30),(R (R Z5030 u15 15) u79 79),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u57 Z2102 57),(R Z5666 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3012 57),(R Z6970 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4392,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1496 u94 94),(R Z5157 u107 107),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z5824,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3353,Z7301,Z3353,Z3353⟩⟩,⟨⟨Z879,Z4634,Z879,Z879⟩,⟨Z1770,(R Z5303 u87 87),Z1770,Z1770⟩,⟨(R u53 Z2726 53),(R Z6214 u44 44),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3651,(R Z7574 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,(R (R Z7826 u44 44) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1127 u94 94),(R (R Z4962 u15 15) u79 79),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1986,(R Z5480 u107 107),Z1986,Z1986⟩,⟨Z2909,(R (R Z6674 u44 44) u46 46),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z340 4),(R Z4252 u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1340 u94 94),(R (R Z5053 u15 15) u79 79),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2213 u44 44),(R Z5702 u124 124),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7030 u44 44) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4484,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1554 32),Z5192,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2582,(R Z5861 u124 124),Z2582,Z2582⟩,⟨Z3418,Z7423,Z3418,Z3418⟩⟩,⟨⟨Z916,Z4701,Z916,Z916⟩,⟨(R u4 Z1831 4),(R Z5331 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2748 117),(R Z6334 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3712,(R (R Z7626 u44 44) u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4088 u15 15) u79 79) u107 107),(R Z7846 u44 44),(R u68 Z165 68)⟩,⟨(R u32 Z1191 32),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2027,Z5526,Z2027,Z2027⟩,⟨(R u121 Z2934 121),Z6782,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4295,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1375,(R Z5079 u107 107),Z1375,Z1375⟩,⟨Z2334,(R (R (R Z5758 u106 106) u107 107) u124 124),Z2334,Z2334⟩,⟨Z3237,(R Z7144 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z644,Z4532,Z644,Z644⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5221 u87 87),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2660,Z5994,Z2660,Z2660⟩,⟨Z3498,(R Z7457 u46 46),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4905 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),Z5369,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2780 117),Z6407,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3759,(R Z7673 u44 44),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3828,Z7720,(R u1 Z13 1)⟩,⟨(R u53 Z1027 53),(R (R (R Z4929 u15 15) u79 79) u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1943,(R Z5405 u124 124),Z1943,Z1943⟩,⟨(R u117 Z2833 117),(R Z6513 u44 44),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4128,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2077 u112 112),Z5573,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2955 57),(R (R Z6877 u44 44) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z450,Z4362,Z450,Z450⟩,⟨(R Z1441 u96 96),Z5132,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2413,(R Z5794 u107 107),Z2413,Z2413⟩,⟨Z3317,(R Z7261 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z4600 u107 107),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1720,(R (R Z5281 u87 87) u107 107),Z1720,Z1720⟩,⟨Z2698,Z6138,Z2698,Z2698⟩,⟨Z3601,(R Z7511 u64 64),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R Z7788 u44 44),(R u65 Z33 65)⟩,⟨Z1099,(R (R Z4948 u15 15) u79 79),Z1099,Z1099⟩,⟨Z1968,(R Z5444 u106 106),Z1968,Z1968⟩,⟨Z2895,(R Z6610 u44 44),Z2895,Z2895⟩⟩,⟨⟨Z277,(R Z4198 u87 87),Z277,Z277⟩,⟨Z1302,(R (R Z5034 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2145,Z5682,Z2145,Z2145⟩,⟨(R u121 Z3038 121),(R Z6978 u46 46),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z546,(R Z4409 u124 124),Z546,Z546⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5164 u107 107),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5830,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3372,(R (R Z7391 u44 44) u64 64),Z3372,Z3372⟩⟩,⟨⟨Z888,Z4676,Z888,Z888⟩,⟨Z1788,(R (R Z5311 u87 87) u124 124),Z1788,Z1788⟩,⟨(R u53 Z2731 53),Z6262,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3675,(R Z7584 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3954,(R Z7832 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1134,(R (R Z4967 u15 15) u79 79),Z1134,Z1134⟩,⟨Z2000,Z5494,Z2000,Z2000⟩,⟨(R u57 Z2917 57),(R (R Z6685 u44 44) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4266,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1346,(R Z5057 u87 87),Z1346,Z1346⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z5707,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7036 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4498,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1560 32),(R Z5197 u87 87),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2607,(R Z5866 u124 124),Z2607,Z2607⟩,⟨Z3425,(R Z7430 u46 46),Z3425,Z3425⟩⟩,⟨⟨Z935,Z4707,Z935,Z935⟩,⟨(R u68 Z1851 68),Z5339,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),Z6350,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3718,Z7637,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4100 u15 15) u79 79),(R (R Z7851 u46 46) u64 64),(R u68 Z169 68)⟩,⟨Z1205,(R (R Z4997 u15 15) u79 79),Z1205,Z1205⟩,⟨(R u48 Z2032 48),Z5530,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2939 121),(R Z6801 u44 44),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4302 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1385,Z5084,Z1385,Z1385⟩,⟨Z2345,(R Z5766 u106 106),Z2345,Z2345⟩,⟨Z3246,(R (R Z7166 u44 44) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z680 78),Z4546,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1614 32),(R Z5227 u87 87),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2665,Z6018,Z2665,Z2665⟩,⟨Z3505,(R Z7474 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4910 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1900 117),(R (R Z5379 u106 106) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2784 117),Z6425,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3763,(R (R Z7678 u44 44) u46 46),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R (R Z7726 u44 44) u64 64),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z4934 u15 15) u79 79) u87 87) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1949 u46 46),Z5411,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2844 117),(R Z6519 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4150 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2081 u112 112),Z5583,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2981 121),Z6940,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4376,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5137,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z5806 u107 107),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3323,(R Z7277 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4612 u107 107) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R Z5286 u87 87),Z1735,Z1735⟩,⟨Z2715,Z6162,Z2715,Z2715⟩,⟨Z3621,Z7555,Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3875,(R Z7803 u44 44),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,(R (R Z4952 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1973,Z5453,Z1973,Z1973⟩,⟨Z2901,(R Z6633 u44 44),Z2901,Z2901⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4218 u87 87) u107 107),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1322,(R (R (R Z5044 u15 15) u79 79) u124 124),Z1322,Z1322⟩,⟨(R Z2160 u44 44),Z5693,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7003,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4418,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u30 Z1507 30),Z5170,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5853,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3382,(R Z7410 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z897,Z4686,Z897,Z897⟩,⟨Z1814,(R Z5318 u107 107),Z1814,Z1814⟩,⟨(R u117 Z2737 117),Z6302,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3684,(R Z7601 u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4060 u15 15) u79 79),(R (R Z7836 u44 44) u64 64),(R u4 Z145 4)⟩,⟨Z1146,(R (R Z4971 u15 15) u79 79),Z1146,Z1146⟩,⟨Z2008,(R Z5500 u124 124),Z2008,Z2008⟩,⟨(R u57 Z2922 57),(R Z6708 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4276 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1361,(R Z5067 u87 87),Z1361,Z1361⟩,⟨(R Z2316 u46 46),Z5739,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3207 u94 94),Z7079,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z619,(R Z4504 u124 124),Z619,Z619⟩,⟨Z1568,(R Z5202 u87 87),Z1568,Z1568⟩,⟨Z2611,(R Z5872 u124 124),Z2611,Z2611⟩,⟨Z3443,Z7438,Z3443,Z3443⟩⟩,⟨⟨Z952,(R Z4722 u124 124),Z952,Z952⟩,⟨(R u68 Z1859 68),Z5357,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),Z6377,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3733,Z7641,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4109 u15 15) u79 79) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5001 u15 15) u79 79),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u48 Z2041 48),(R Z5545 u106 106),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z2943 121),Z6820,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4310,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1391,Z5090,Z1391,Z1391⟩,⟨(R u78 Z2383 78),(R Z5778 u106 106),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3257,(R Z7210 u44 44),Z3257,Z3257⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4556 u106 106) u107 107),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1623 32),(R Z5234 u87 87),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2670,Z6054,Z2670,Z2670⟩,⟨Z3538,(R (R Z7479 u44 44) u46 46),Z3538,Z3538⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4915 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1909 117),(R Z5386 u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2788 117),(R Z6446 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3780,(R Z7683 u46 46),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R Z7731 u64 64),(R u65 Z25 65)⟩,⟨(R u117 Z1069 117),(R (R Z4938 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1954,(R Z5416 u124 124),Z1954,Z1954⟩,⟨(R Z2880 u64 64),(R Z6531 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z250 u14 14),Z4174,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1279 121),(R (R (R Z5025 u15 15) u79 79) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z5658,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3002 57),(R Z6954 u44 44),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z493,(R Z4383 u106 106),Z493,Z493⟩,⟨Z1484,(R Z5149 u106 106),Z1484,Z1484⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),(R Z5813 u107 107),(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩,⟨Z3339,(R Z7285 u44 44),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z851 65),Z4626,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u106 106),(R Z5298 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2721 53),Z6182,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3641,(R Z7561 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R (R Z7811 u44 44) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1123 u94 94),(R (R (R Z4957 u15 15) u79 79) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1977,(R Z5475 u107 107),Z1977,Z1977⟩,⟨Z2905,(R Z6654 u44 44),Z2905,Z2905⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z4238 u87 87),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R Z1336 u94 94),(R (R (R Z5048 u15 15) u79 79) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2206,Z5698,Z2206,Z2206⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7026 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4475 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5186,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2572,(R Z5857 u124 124),Z2572,Z2572⟩,⟨Z3412,(R Z7419 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z911,Z4693,Z911,Z911⟩,⟨Z1818,Z5325,Z1818,Z1818⟩,⟨(R u117 Z2742 117),Z6318,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3692,(R Z7617 u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4080 u15 15) u79 79),(R Z7842 u64 64),(R u68 Z161 68)⟩,⟨Z1182,(R (R (R Z4976 u15 15) u79 79) u124 124),Z1182,Z1182⟩,⟨Z2021,(R Z5507 u124 124),Z2021,Z2021⟩,⟨(R u121 Z2930 121),(R Z6726 u44 44),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4290,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1370,Z5074,Z1370,Z1370⟩,⟨Z2322,Z5749,Z2322,Z2322⟩,⟨(R Z3232 u64 64),(R Z7094 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4512,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5212 u87 87) u106 106),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2634,Z5974,Z2634,Z2634⟩,⟨Z3489,Z7442,Z3489,Z3489⟩⟩,⟨⟨Z967,Z4730,Z967,Z967⟩,⟨(R u68 Z1864 68),Z5362,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),Z6390,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3739,Z7657,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4114 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1234 u96 96),(R (R Z5007 u15 15) u79 79),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2053,(R Z5555 u107 107),Z2053,Z2053⟩,⟨(R u57 Z2947 57),Z6827,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4328,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1395 32),Z5101,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2401,(R (R Z5783 u106 106) u124 124),Z2401,Z2401⟩,⟨Z3261,(R Z7223 u46 46),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z696 78),(R Z4569 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1689 65),(R Z5263 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,(R Z6086 u46 46),Z2677,Z2677⟩,⟨Z3570,(R Z7487 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4920 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1917 117),Z5391,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2809 53),Z6470,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3787,Z7699,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R Z7717 u64 64),(R u1 Z8 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z4926 u15 15) u79 79) u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1936,Z5396,Z1936,Z1936⟩,⟨(R u53 Z2820 53),Z6502,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4122 u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5012 u15 15) u79 79) u106 106) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2066,(R Z5563 u124 124),Z2066,Z2066⟩,⟨(R u57 Z2952 57),(R Z6869 u44 44),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4352,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1413 32),(R Z5128 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u48 Z2407 48),(R Z5791 u107 107),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7245,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4584 u106 106),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u65 Z1703 65),(R (R Z5276 u87 87) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2684,Z6122,Z2684,Z2684⟩,⟨Z3591,(R Z7508 u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R Z7782 u44 44),(R u65 Z30 65)⟩,⟨Z1088,(R (R Z4944 u15 15) u79 79),Z1088,Z1088⟩,⟨Z1963,Z5427,Z1963,Z1963⟩,⟨Z2892,Z6594,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z268 78),(R Z4190 u87 87),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1296,(R (R Z5031 u15 15) u79 79),Z1296,Z1296⟩,⟨(R u121 Z2126 121),(R Z5668 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3013 57),Z6971,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4398,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R Z1497 u94 94),(R Z5159 u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z5825 u124 124),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3355,Z7304,Z3355,Z3355⟩⟩,⟨⟨Z882,(R Z4640 u124 124),Z882,Z882⟩,⟨Z1771,(R (R Z5304 u87 87) u124 124),Z1771,Z1771⟩,⟨(R u53 Z2727 53),(R Z6218 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3671,Z7575,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3885,(R Z7827 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1128 u94 94),(R (R (R Z4963 u15 15) u79 79) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1990,Z5482,Z1990,Z1990⟩,⟨Z2910,(R Z6677 u44 44),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z341 4),Z4254,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1341,(R (R (R Z5054 u15 15) u79 79) u124 124),Z1341,Z1341⟩,⟨(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),Z5704,(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7031 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4489,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1555 32),(R Z5193 u87 87),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2585,Z5862,Z2585,Z2585⟩,⟨Z3420,Z7425,Z3420,Z3420⟩⟩,⟨⟨Z917,Z4704,Z917,Z917⟩,⟨(R u4 Z1834 4),Z5332,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),Z6338,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3713,(R (R Z7629 u46 46) u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4090 u15 15) u79 79),(R (R Z7847 u44 44) u64 64),(R u68 Z166 68)⟩,⟨Z1192,(R (R (R Z4993 u15 15) u79 79) u107 107),Z1192,Z1192⟩,⟨Z2028,Z5527,Z2028,Z2028⟩,⟨(R u121 Z2936 121),Z6787,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4296,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1377,Z5080,Z1377,Z1377⟩,⟨Z2339,(R (R Z5760 u106 106) u107 107),Z2339,Z2339⟩,⟨Z3243,(R Z7153 u44 44),Z3243,Z3243⟩⟩,⟨⟨Z645,Z4533,Z645,Z645⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5223 u87 87),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2661,Z5998,Z2661,Z2661⟩,⟨Z3500,(R Z7460 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4906 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),Z5372,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2781 117),Z6414,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3760,Z7675,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R Z7722 u64 64),(R u1 Z14 1)⟩,⟨(R u53 Z1036 53),(R (R (R Z4931 u15 15) u79 79) u87 87),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1945 u46 46),Z5407,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2834 117),(R Z6514 u44 44),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4130,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1265 121),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2078 u112 112),(R Z5574 u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2956 57),Z6904,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z456,Z4364,Z456,Z456⟩,⟨(R (R Z1442 u96 96) u124 124),Z5133,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2415,(R Z5795 u107 107),Z2415,Z2415⟩,⟨Z3318,(R Z7264 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4602 u107 107),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1726,(R (R (R Z5282 u87 87) u107 107) u124 124),Z1726,Z1726⟩,⟨Z2699,Z6145,Z2699,Z2699⟩,⟨Z3613,(R Z7521 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R Z7789 u44 44),(R u65 Z34 65)⟩,⟨Z1103,(R (R (R Z4949 u15 15) u79 79) u124 124),Z1103,Z1103⟩,⟨Z1970,Z5446,Z1970,Z1970⟩,⟨Z2897,(R Z6614 u46 46),Z2897,Z2897⟩⟩,⟨⟨Z281,(R Z4200 u87 87),Z281,Z281⟩,⟨(R u30 Z1305 30),(R (R Z5035 u15 15) u79 79),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5683,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u121 Z3040 121),(R Z6981 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4410 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5166,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5831,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3373,Z7405,Z3373,Z3373⟩⟩,⟨⟨Z891,Z4678,Z891,Z891⟩,⟨Z1790,(R Z5312 u87 87),Z1790,Z1790⟩,⟨(R u53 Z2732 53),(R Z6274 u44 44),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3677,Z7585,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4052 u15 15) u79 79),(R (R Z7833 u44 44) u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,(R (R Z4968 u15 15) u79 79),Z1135,Z1135⟩,⟨Z2001,Z5495,Z2001,Z2001⟩,⟨(R u57 Z2918 57),(R (R Z6686 u44 44) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4270,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1347,(R Z5061 u87 87),Z1347,Z1347⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R Z5708 u106 106) u107 107),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3196,(R Z7048 u44 44),Z3196,Z3196⟩⟩,⟨⟨Z595,Z4500,Z595,Z595⟩,⟨(R u32 Z1562 32),(R (R Z5198 u87 87) u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2608,(R Z5867 u124 124),Z2608,Z2608⟩,⟨Z3427,Z7431,Z3427,Z3427⟩⟩,⟨⟨Z938,Z4708,Z938,Z938⟩,⟨(R u68 Z1853 68),Z5352,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z6354,Z2753,Z2753⟩,⟨Z3719,(R Z7638 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4104 u15 15) u79 79),(R Z7852 u64 64),(R u68 Z170 68)⟩,⟨Z1221,(R (R Z4998 u15 15) u79 79),Z1221,Z1221⟩,⟨Z2033,Z5531,Z2033,Z2033⟩,⟨(R u121 Z2940 121),Z6803,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4303 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,(R Z5085 u124 124),Z1388,Z1388⟩,⟨Z2346,(R Z5767 u106 106),Z2346,Z2346⟩,⟨Z3247,(R Z7197 u44 44),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z682 78),Z4548,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5229 u87 87),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2666,Z6022,Z2666,Z2666⟩,⟨Z3531,Z7476,Z3531,Z3531⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),(R Z5381 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),Z6426,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3775,(R Z7679 u44 44),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R Z7727 u46 46),(R u65 Z20 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4935 u15 15) u79 79) u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1950 u46 46),(R Z5412 u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2846 117),Z6526,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z225,Z4166,Z225,Z225⟩,⟨(R u121 Z1274 121),(R (R (R Z5021 u15 15) u79 79) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2082 u112 112),Z5586,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2999,(R Z6941 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z472 78),Z4380,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1447,(R Z5139 u107 107),Z1447,Z1447⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R Z5808 u107 107) u124 124),(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,⟨Z3331,(R Z7282 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z843 65),(R Z4614 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R Z5288 u87 87),Z1744,Z1744⟩,⟨(R Z2716 u124 124),Z6170,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3633,(R Z7556 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3876,(R Z7804 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1115,(R (R Z4954 u15 15) u79 79),Z1115,Z1115⟩,⟨Z1974,(R Z5465 u106 106),Z1974,Z1974⟩,⟨Z2902,(R Z6634 u44 44),Z2902,Z2902⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4222 u87 87),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1328,(R (R Z5045 u15 15) u79 79),Z1328,Z1328⟩,⟨(R Z2161 u46 46),Z5694,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z7005 u46 46),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4472,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u30 Z1509 30),Z5171,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5854 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3384,Z7412,Z3384,Z3384⟩⟩,⟨⟨Z899,Z4688,Z899,Z899⟩,⟨(R Z1815 u107 107),Z5319,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2738 117),Z6305,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3689,Z7602,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4064 u15 15) u79 79),(R Z7837 u46 46),(R u4 Z152 4)⟩,⟨Z1151,(R (R Z4973 u15 15) u79 79),Z1151,Z1151⟩,⟨Z2010,Z5502,Z2010,Z2010⟩,⟨(R u57 Z2926 57),(R Z6710 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4278 u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1363,(R (R Z5070 u87 87) u124 124),Z1363,Z1363⟩,⟨(R Z2318 u46 46),Z5741,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3208 u94 94),(R Z7081 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4509,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1571,(R Z5207 u87 87),Z1571,Z1571⟩,⟨Z2613,Z5958,Z2613,Z2613⟩,⟨Z3445,(R Z7439 u44 44),Z3445,Z3445⟩⟩,⟨⟨Z958,(R Z4724 u124 124),Z958,Z958⟩,⟨(R u68 Z1860 68),Z5358,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),Z6378,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3735,(R Z7642 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4111 u15 15) u79 79) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1231 u87 87),(R (R (R Z5002 u15 15) u79 79) u106 106),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u48 Z2044 48),(R (R Z5548 u106 106) u124 124),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2944 121),(R Z6824 u44 44),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4312,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,Z5094,Z1392,Z1392⟩,⟨(R u78 Z2384 78),(R Z5779 u106 106),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3258,Z7216,Z3258,Z3258⟩⟩,⟨⟨(R u78 Z689 78),(R Z4560 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5250 u87 87),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2671,Z6070,Z2671,Z2671⟩,⟨Z3539,(R Z7480 u44 44),Z3539,Z3539⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4917 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1911 117),(R (R Z5387 u107 107) u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2789 117),Z6450,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3782,(R (R Z7684 u46 46) u64 64),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R Z7772 u46 46),(R u65 Z26 65)⟩,⟨(R Z1070 u87 87),(R (R Z4940 u15 15) u79 79),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1955,Z5417,Z1955,Z1955⟩,⟨(R Z2881 u64 64),Z6570,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z251,(R Z4178 u124 124),Z251,Z251⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5026 u15 15) u79 79) u107 107) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2093 57),(R Z5660 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3003 57),Z6965,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4386 u107 107),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1485,(R Z5153 u106 106),Z1485,Z1485⟩,⟨(R u48 Z2463 48),(R (R Z5815 u107 107) u124 124),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3341,(R (R Z7286 u44 44) u64 64),Z3341,Z3341⟩⟩,⟨⟨Z859,Z4628,Z859,Z859⟩,⟨(R Z1763 u106 106),(R Z5299 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2722 53),Z6186,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3644,(R (R Z7563 u46 46) u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R Z7822 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1124 u94 94),(R (R Z4958 u15 15) u79 79),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1981,(R Z5476 u107 107),Z1981,Z1981⟩,⟨Z2906,(R Z6658 u46 46),Z2906,Z2906⟩⟩,⟨⟨Z334,(R (R Z4242 u87 87) u124 124),Z334,Z334⟩,⟨(R Z1337 u94 94),(R (R Z5049 u15 15) u79 79),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2207,(R Z5699 u124 124),Z2207,Z2207⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7027 u44 44) u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4476 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u30 Z1518 30),Z5188,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2573,Z5858,Z2573,Z2573⟩,⟨Z3413,Z7420,Z3413,Z3413⟩⟩,⟨⟨Z913,Z4696,Z913,Z913⟩,⟨(R u4 Z1822 4),Z5326,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),Z6322,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3707,Z7621,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4081 u15 15) u79 79) u106 106),(R (R Z7843 u44 44) u46 46),(R u68 Z162 68)⟩,⟨(R u32 Z1184 32),(R (R Z4977 u15 15) u79 79),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2024,Z5508,Z2024,Z2024⟩,⟨(R u121 Z2931 121),Z6740,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4291,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1372,Z5076,Z1372,Z1372⟩,⟨Z2323,(R Z5751 u124 124),Z2323,Z2323⟩,⟨(R Z3233 u64 64),(R Z7102 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4516 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5214 u87 87),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2635,Z5978,Z2635,Z2635⟩,⟨Z3491,(R Z7443 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R Z968 u87 87),Z4731,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1865,(R Z5364 u107 107),Z1865,Z1865⟩,⟨(R u53 Z2761 53),Z6394,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3741,(R Z7659 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4115 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1235,(R (R Z5008 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2057,(R (R Z5556 u107 107) u124 124),Z2057,Z2057⟩,⟨(R u57 Z2948 57),(R Z6828 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4332 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1398,Z5109,Z1398,Z1398⟩,⟨(R u48 Z2402 48),(R Z5785 u106 106),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3263,(R Z7226 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4572 u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1692 65),(R (R Z5265 u87 87) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,Z6102,Z2678,Z2678⟩,⟨Z3572,(R Z7488 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4921 u15 15) u79 79) u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1919,Z5392,Z1919,Z1919⟩,⟨(R u53 Z2810 53),(R Z6474 u44 44),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3789,(R Z7700 u44 44),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R Z7718 u44 44),(R u1 Z9 1)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z4927 u15 15) u79 79) u87 87) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,Z5403,Z1937,Z1937⟩,⟨(R u53 Z2821 53),Z6509,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4124 u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1250 57),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2068,Z5565,Z2068,Z2068⟩,⟨(R u57 Z2953 57),(R Z6873 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z436,Z4354,Z436,Z436⟩,⟨Z1422,(R Z5129 u107 107),Z1422,Z1422⟩,⟨(R u48 Z2409 48),(R Z5792 u107 107),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7247 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z758,(R Z4588 u106 106),Z758,Z758⟩,⟨Z1706,(R (R Z5277 u87 87) u107 107),Z1706,Z1706⟩,⟨Z2693,Z6126,Z2693,Z2693⟩,⟨Z3593,Z7509,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R Z7786 u64 64),(R u65 Z31 65)⟩,⟨(R u30 Z1090 30),(R (R Z4946 u15 15) u79 79),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1965,(R Z5428 u124 124),Z1965,Z1965⟩,⟨Z2893,Z6602,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z269 78),(R Z4194 u87 87),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u30 Z1299 30),(R (R Z5032 u15 15) u79 79),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u121 Z2128 121),(R (R Z5669 u106 106) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3014 57),Z6973,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),Z4400,(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R Z1498 u94 94),(R Z5161 u107 107),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2507,Z5826,Z2507,Z2507⟩,⟨Z3357,(R Z7383 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z885,Z4648,Z885,Z885⟩,⟨Z1782,(R Z5308 u87 87),Z1782,Z1782⟩,⟨(R u53 Z2728 53),Z6226,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3672,Z7581,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3911,(R (R Z7829 u46 46) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1130,(R (R Z4964 u15 15) u79 79),Z1130,Z1130⟩,⟨Z1995,Z5484,Z1995,Z1995⟩,⟨Z2911,(R Z6678 u44 44),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z345 4),Z4256,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1342,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1342,Z1342⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),(R Z5705 u124 124),(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7033 u46 46) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4491,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1557 32),(R Z5194 u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2601,Z5864,Z2601,Z2601⟩,⟨Z3422,Z7428,Z3422,Z3422⟩⟩,⟨⟨Z928,Z4705,Z928,Z928⟩,⟨(R u4 Z1837 4),Z5334,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),Z6342,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3715,Z7634,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4092 u15 15) u79 79),(R (R Z7848 u44 44) u64 64),(R u68 Z167 68)⟩,⟨(R u32 Z1197 32),(R (R Z4994 u15 15) u79 79),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2029,Z5528,Z2029,Z2029⟩,⟨(R u121 Z2937 121),(R Z6792 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z384,Z4298,Z384,Z384⟩,⟨Z1379,Z5082,Z1379,Z1379⟩,⟨Z2342,(R Z5762 u106 106),Z2342,Z2342⟩,⟨Z3244,(R Z7164 u44 44),Z3244,Z3244⟩⟩,⟨⟨(R Z651 u79 79),Z4536,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1611 32),(R (R Z5225 u87 87) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2662,Z6006,Z2662,Z2662⟩,⟨Z3501,(R Z7467 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4907 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1888 53),(R Z5374 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2782 117),Z6418,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3761,Z7676,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R (R Z7723 u44 44) u46 46),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z4932 u15 15) u79 79) u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1946 u46 46),Z5408,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2835 117),(R Z6515 u44 44),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4134,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2079,Z5576,Z2079,Z2079⟩,⟨(R u121 Z2977 121),Z6933,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4366,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5134,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2418,(R Z5802 u107 107),Z2418,Z2418⟩,⟨Z3319,(R Z7271 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z814 1),(R Z4604 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,(R (R Z5283 u87 87) u107 107),Z1729,Z1729⟩,⟨(R Z2713 u124 124),Z6146,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3619,(R Z7538 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3873,(R (R Z7790 u44 44) u64 64),Z35⟩,⟨Z1105,(R (R Z4950 u15 15) u79 79),Z1105,Z1105⟩,⟨Z1971,Z5448,Z1971,Z1971⟩,⟨Z2899,Z6622,Z2899,Z2899⟩⟩,⟨⟨Z291,(R Z4212 u87 87),Z291,Z291⟩,⟨Z1312,(R (R Z5042 u15 15) u79 79),Z1312,Z1312⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5684 u124 124),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R (R Z3073 u44 44) u64 64),Z6983,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4411 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5168,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5834,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3375,(R Z7406 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z892,Z4679,Z892,Z892⟩,⟨Z1803,Z5313,Z1803,Z1803⟩,⟨(R u53 Z2735 53),Z6294,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3679,(R Z7587 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4056 u15 15) u79 79) u87 87),(R Z7834 u44 44),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1137,Z1137⟩,⟨Z2004,(R Z5496 u124 124),Z2004,Z2004⟩,⟨(R u57 Z2920 57),Z6702,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4272,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1349,(R (R Z5064 u87 87) u107 107),Z1349,Z1349⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z5726,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3205,Z7076,Z3205,Z3205⟩⟩,⟨⟨Z599,(R Z4501 u124 124),Z599,Z599⟩,⟨Z1564,(R (R Z5199 u87 87) u107 107),Z1564,Z1564⟩,⟨Z2609,Z5868,Z2609,Z2609⟩,⟨Z3430,(R Z7433 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z941,Z4714,Z941,Z941⟩,⟨(R u68 Z1854 68),(R Z5353 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),Z6358,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3721,(R Z7639 u46 46),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4106 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1224,(R (R (R Z4999 u15 15) u79 79) u124 124),Z1224,Z1224⟩,⟨(R u48 Z2038 48),Z5540,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2941 121),(R Z6817 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4306,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1389,Z5086,Z1389,Z1389⟩,⟨Z2347,(R Z5774 u106 106),Z2347,Z2347⟩,⟨Z3255,(R Z7198 u46 46),Z3255,Z3255⟩⟩,⟨⟨(R u78 Z683 78),Z4552,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5231 u87 87),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2667,Z6042,Z2667,Z2667⟩,⟨Z3534,Z7477,Z3534,Z3534⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4912 u15 15) u79 79) u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1905 117),(R Z5382 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2786 117),(R Z6430 u44 44),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3776,(R Z7680 u44 44),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R Z7728 u46 46),(R u65 Z22 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z4936 u15 15) u79 79) u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1951,Z5414,Z1951,Z1951⟩,⟨Z2859,(R Z6529 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z228,Z4169,Z228,Z228⟩,⟨(R u121 Z1276 121),(R (R (R Z5023 u15 15) u79 79) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z5655,Z2083,Z2083⟩,⟨(R u57 Z3000 57),(R Z6942 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4381 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u30 Z1450 30),Z5140,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),(R Z5810 u107 107),(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩,⟨Z3335,(R (R Z7283 u44 44) u46 46),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z845 65),(R Z4616 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u106 106),(R Z5290 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2717 u124 124),Z6174,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3635,(R Z7558 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3877,(R Z7809 u44 44),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1118,(R (R Z4955 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1975,(R Z5467 u106 106),Z1975,Z1975⟩,⟨Z2903,Z6646,Z2903,Z2903⟩⟩,⟨⟨(R Z329 u79 79),(R Z4233 u87 87),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1330,(R (R Z5046 u15 15) u79 79),Z1330,Z1330⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5695 u124 124),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7021 u64 64),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4473 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5178,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5855,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3385,Z7417,Z3385,Z3385⟩⟩,⟨⟨Z901,Z4690,Z901,Z901⟩,⟨(R Z1816 u107 107),Z5321,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2740 117),Z6306,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3690,(R Z7604 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4068 u15 15) u79 79),Z7840,(R u4 Z158 4)⟩,⟨Z1152,(R (R Z4974 u15 15) u79 79),Z1152,Z1152⟩,⟨Z2012,Z5505,Z2012,Z2012⟩,⟨(R u57 Z2928 57),Z6716,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4282,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1364,(R Z5071 u87 87),Z1364,Z1364⟩,⟨(R Z2319 u46 46),Z5745,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3209 u94 94),Z7087,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4510,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1592,(R Z5208 u87 87),Z1592,Z1592⟩,⟨Z2621,Z5962,Z2621,Z2621⟩,⟨Z3446,(R Z7440 u46 46),Z3446,Z3446⟩⟩,⟨⟨(R Z964 u87 87),(R Z4726 u124 124),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1862 68),Z5359,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R Z6382 u44 44),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3737,(R Z7655 u44 44),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z175,(R (R (R Z4112 u15 15) u79 79) u124 124),Z175,Z175⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5004 u15 15) u79 79),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u48 Z2047 48),(R Z5550 u106 106),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2945 121),(R Z6825 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4314,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,Z5096,Z1393,Z1393⟩,⟨(R u78 Z2394 78),(R (R Z5780 u106 106) u124 124),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3259,Z7221,Z3259,Z3259⟩⟩,⟨⟨(R u78 Z691 78),(R Z4565 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u1 Z1663 1),(R Z5252 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2674,Z6077,Z2674,Z2674⟩,⟨Z3540,(R (R Z7482 u44 44) u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),(R Z5388 u107 107),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2807 53),Z6458,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3783,(R Z7686 u64 64),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R Z7775 u64 64),(R u65 Z27 65)⟩,⟨Z1076,(R (R Z4941 u15 15) u79 79),Z1076,Z1076⟩,⟨Z1959,Z5419,Z1959,Z1959⟩,⟨(R Z2883 u64 64),Z6577,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z254 u14 14),Z4182,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1288,(R (R (R Z5027 u15 15) u79 79) u107 107),Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z5661,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3010 57),(R Z6966 u44 44),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4388 u107 107),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1487,(R (R Z5154 u106 106) u124 124),Z1487,Z1487⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R Z5816 u107 107),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3351,(R (R Z7289 u46 46) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z864,Z4629,Z864,Z864⟩,⟨(R Z1764 u106 106),(R (R Z5300 u87 87) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2724 53),Z6202,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3645,(R Z7566 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R (R Z7823 u44 44) u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1125,(R (R Z4960 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1982,(R Z5477 u107 107),Z1982,Z1982⟩,⟨Z2907,Z6666,Z2907,Z2907⟩⟩,⟨⟨(R u4 Z335 4),(R Z4246 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1338,(R (R (R Z5051 u15 15) u79 79) u124 124),Z1338,Z1338⟩,⟨(R Z2210 u44 44),Z5700,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7028 u44 44),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4478 u107 107),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u30 (R Z1525 u14 14) 30),Z5189,(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨Z2576,Z5859,Z2576,Z2576⟩,⟨Z3415,Z7421,Z3415,Z3415⟩⟩,⟨⟨Z914,(R Z4697 u124 124),Z914,Z914⟩,⟨(R u4 Z1825 4),Z5328,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),Z6326,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3708,(R Z7622 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4083 u15 15) u79 79) u106 106),(R (R Z7844 u44 44) u46 46),(R u68 Z163 68)⟩,⟨Z1186,(R (R Z4978 u15 15) u79 79),Z1186,Z1186⟩,⟨Z2025,(R Z5522 u106 106),Z2025,Z2025⟩,⟨(R u121 Z2932 121),(R Z6744 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4292,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1373,Z5077,Z1373,Z1373⟩,⟨Z2325,(R (R Z5753 u106 106) u107 107),Z2325,Z2325⟩,⟨(R Z3234 u64 64),(R Z7123 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4520 u107 107),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5217 u87 87),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2648,Z5982,Z2648,Z2648⟩,⟨Z3493,Z7455,Z3493,Z3493⟩⟩,⟨⟨(R Z969 u87 87),Z4732,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1871,Z5365,Z1871,Z1871⟩,⟨(R u53 Z2762 53),Z6402,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3756,(R Z7663 u46 46),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),(R (R Z4116 u15 15) u79 79),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u57 Z1239 57),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2059,(R Z5558 u107 107),Z2059,Z2059⟩,⟨(R u57 Z2949 57),(R Z6838 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4340,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1401 32),(R Z5112 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u48 Z2403 48),(R (R Z5787 u106 106) u124 124),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3292,Z7235,Z3292,Z3292⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4574 u106 106),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1694 65),(R Z5266 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,Z6110,Z2680,Z2680⟩,⟨Z3574,(R Z7500 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4922 u15 15) u79 79) u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,Z5393,Z1924,Z1924⟩,⟨(R u53 Z2817 53),Z6486,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3801,(R Z7701 u46 46),Z3801,Z3801⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29485 ok29485)
