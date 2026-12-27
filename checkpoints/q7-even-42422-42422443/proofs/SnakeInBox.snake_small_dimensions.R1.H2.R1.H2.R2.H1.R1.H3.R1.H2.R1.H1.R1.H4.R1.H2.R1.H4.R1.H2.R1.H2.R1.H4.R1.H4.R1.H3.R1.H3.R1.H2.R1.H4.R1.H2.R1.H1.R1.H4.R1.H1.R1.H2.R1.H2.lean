import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s32855 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342697) (lf 990899681301659686) (lf 90117)) (node (lf 7046832169) (lf 8412526040109193527340) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 8855401037858544992332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941707) (lf 5903597691702104670220) (lf 1941707) (lf 1941707))) (node (node (lf 1384601) (lf 112159112134702) (lf 8191327260602071187536) (lf 1384601)) (node (lf 11879686289) (lf 1080962874132037678) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257321074708) (lf 1035951067651424352) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 974931) (lf 738668408241160206) (lf 974931) (lf 974931))) (node (node (lf 1728659) (lf 131950455947318) (lf 1728659) (lf 1728659)) (node (lf 1531963) (lf 98964100005940) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1130525562193559572) (lf 1826911) (lf 1826911)) (node (lf 2089201) (lf 6789122477532624715798) (lf 2089201) (lf 2089201))) (node (node (lf 4228046863) (lf 1080983764853276679) (lf 4228046863) (lf 4228046863)) (node (lf 13490512067) (lf 1080981565829988406) (lf 13490512067) (lf 13490512067)) (node (lf 130307766132933) (lf 1130525564072607792) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391803) (lf 7674638256163890004000) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138823) (lf 3252619) (lf 7969930285327948841008) (lf 1138823)) (node (lf 3959808043) (lf 7896044227642150830124) (lf 3959808043) (lf 3959808043)) (node (lf 999913480043151502) (lf 1026932873280389196) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7584194605) (lf 8191093036038052151308) (lf 7584194605) (lf 7584194605))) (node (node (lf 42334217674763) (lf 139647037456430) (lf 42334217674763) (lf 42334217674763)) (node (lf 12550824083) (lf 1008908577555300398) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1022395190134030348) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 999877188910546958) (lf 2056371) (lf 2056371))) (node (node (lf 117657945956486) (lf 1080966172666970119) (lf 117657945956486) (lf 117657945956486)) (node (lf 4228341815) (lf 9371864822732938641460) (lf 4228341815) (lf 4228341815)) (node (lf 17114603743) (lf 1044959918186889238) (lf 17114603743) (lf 17114603743)) (node (lf 3326217) (lf 990883187553255446) (lf 3326217) (lf 3326217))) (node (node (lf 2885984291) (lf 123153356161031) (lf 2885984291) (lf 2885984291)) (node (lf 7047028805) (lf 125352379449398) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 124807723647036) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260743) (lf 7231979448788838760480) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1351813) (lf 3383707) (lf 999920075904106552) (lf 1351813)) (node (lf 90673421238059478307651596) (lf 8265105209906579554348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553901350691461164236816) (lf 8855446079352376918102) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584210991) (lf 8560172032700990390284) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 1026919677798285319) (lf 1187857) (lf 1187857)) (node (lf 828761849185206420) (lf 1080981565829988398) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510288983) (lf 1130525561656688652) (lf 6510288983) (lf 6510288983)) (node (lf 7986798647) (lf 675621311992741908) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877015) (lf 112159112495180) (lf 14563877015) (lf 14563877015)) (node (lf 12416589985) (lf 9371954894725486215220) (lf 12416589985) (lf 12416589985)) (node (lf 15101321437) (lf 1044959918857977888) (lf 15101321437) (lf 15101321437)) (node (lf 3244321) (lf 855766396733718550) (lf 3244321) (lf 3244321))) (node (node (lf 99517145063587) (lf 126452897874022) (lf 99517145063587) (lf 99517145063587)) (node (lf 6107537483) (lf 8043744288718243676218) (lf 6107537483) (lf 6107537483)) (node (lf 62129454227497) (lf 138003474792510) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178841) (lf 747687702123823140) (lf 3178841) (lf 3178841)))) (node (node (node (lf 598033) (lf 981879285692973100) (lf 7969930293024530235454) (lf 598033)) (node (lf 26941189316623) (lf 8486529189186280128556) (lf 26941189316623) (lf 26941189316623)) (node (lf 680003) (lf 9371954915616207143002) (lf 680003) (lf 680003)) (node (lf 13577312605488510795824) (lf 7674521152677973508110) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456909) (lf 112159112134710) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 125352379449390) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 124809334865934) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 25502253116) (lf 990888684977258516) (lf 25502253116) (lf 25502253116))) (node (node (lf 1319053) (lf 117656670634070) (lf 1319053) (lf 1319053)) (node (lf 112713432342723) (lf 1035930175722176566) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101206689) (lf 1022421580158320678) (lf 15101206689) (lf 15101206689)) (node (lf 3440943) (lf 990910675344359446) (lf 3440943) (lf 3440943))) (node (node (lf 88858040197222780681601030) (lf 94561624244268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12248998395249496195084) (lf 1008908579166224442) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1080992019110232232) (lf 1130522267685158992) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490145) (lf 6789194543922755797030) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286727) (lf 3285391) (lf 8560118009296671146032) (lf 286727)) (node (lf 12416524455) (lf 9371756731943835041836) (lf 12416524455) (lf 12416524455)) (node (lf 14027415695) (lf 8412697194487219961932) (lf 14027415695) (lf 14027415695)) (node (lf 1958091) (lf 990869992742436876) (lf 1958091) (lf 1958091))) (node (node (lf 1006739467) (lf 119852807602183) (lf 999920078051590232) (lf 1006739467)) (node (lf 1080961228892078224) (lf 112155286749230) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48934106587207) (lf 1144037459111116896) (lf 48934106587207) (lf 48934106587207)) (node (lf 679987) (lf 990883187016384526) (lf 679987) (lf 679987))) (node (node (lf 12147957909) (lf 139646432886791) (lf 12147957909) (lf 12147957909)) (node (lf 1414163272303001642) (lf 8043618184630142189620) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 69825498701911) (lf 82470016352278) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162371) (lf 7674566193072293806102) (lf 3162371) (lf 3162371))) (node (node (lf 1288063580436086798) (lf 1144034160575987717) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 14430036163) (lf 1026940568519524406) (lf 14430036163) (lf 14430036163)) (node (lf 9003074085041039229124) (lf 882806688678707256) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522875) (lf 828750296393383968) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3449251) (lf 8191327243009885143088) (lf 1335435)) (node (lf 11611234443) (lf 8486340038001930223660) (lf 11611234443) (lf 11611234443)) (node (lf 1071978770662473870) (lf 9371981929517390020684) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 893005) (lf 7231916387398939181068) (lf 893005) (lf 893005))) (node (node (lf 9887797121270329483268) (lf 837768490630152199) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538930286629) (lf 102262634922030) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 1022407284762116108) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056518695862450) (lf 7969849201842958352398) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797335) (lf 1144016568860000314) (lf 2214797335) (lf 2214797335)) (node (lf 8523341883) (lf 8855401024664405458996) (lf 8523341883) (lf 8523341883)) (node (lf 17114587351) (lf 1022418281220735008) (lf 17114587351) (lf 17114587351)) (node (lf 3178773) (lf 7010555464011580047382) (lf 3178773) (lf 3178773))) (node (node (lf 12013838499) (lf 1035953267547095140) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 1144040757645852726) (lf 13490512069) (lf 13490512069)) (node (lf 9076843046387410583718) (lf 118753900298300) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244369) (lf 8191210140623480274976) (lf 3244369) (lf 3244369)))) (node (node (node (lf 188423) (lf 3506559) (lf 999906875724562492) (lf 188423)) (node (lf 97318390243469) (lf 963864886311043116) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948553) (lf 8855464093750886432854) (lf 16174948553) (lf 16174948553)) (node (lf 16175194343) (lf 5903624714399380570126) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957263) (lf 1080962875676033076) (lf 5435957263) (lf 5435957263)) (node (lf 1098977826827436180) (lf 1026940568519524398) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120967257) (lf 1022405085873045518) (lf 8120967257) (lf 8120967257)) (node (lf 16577781975) (lf 6789122476433113088020) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942553) (lf 1144026463994478599) (lf 14563942553) (lf 14563942553)) (node (lf 104465954111648) (lf 9371972909123995729972) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025179297) (lf 90166597746724) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227941) (lf 7231979443291280621590) (lf 3227941) (lf 3227941))) (node (node (lf 99517413531813) (lf 1144040758250029158) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758980291) (lf 8855401027962940342330) (lf 13758980291) (lf 13758980291)) (node (lf 108807456308923179341512744) (lf 1022431477776384068) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342681) (lf 8191147092427720228900) (lf 3342681) (lf 3342681)))) (node (node (node (lf 79791760605869320014184452) (lf 1026915279751708679) (lf 8191327250706466537534) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 8855473077860397006892) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698602707) (lf 9371972930014716657754) (lf 14698602707) (lf 14698602707)) (node (lf 16175194289) (lf 8559964868217642598414) (lf 16175194289) (lf 16175194289))) (node (node (lf 14027202705) (lf 119855693643830) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407757334) (lf 1144040757645852718) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1558297154224275530) (lf 1022407285298987028) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1720444884563640414) (lf 120956211658772) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1810573) (lf 1144031961552699399) (lf 1810573) (lf 1810573)) (node (lf 8412634141899923931268) (lf 963882476215304246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843875) (lf 1022435873809694758) (lf 843875) (lf 843875)) (node (lf 3260721) (lf 8560289131788860375062) (lf 3260721) (lf 3260721))) (node (node (lf 1035920284480454790) (lf 1008900880973807660) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323589) (lf 1026922977675739194) (lf 130306155323589) (lf 130306155323589)) (node (lf 893003) (lf 1130525566220091472) (lf 893003) (lf 893003)) (node (lf 3424613) (lf 8560081975002093977638) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3457393) (lf 936845484885508144) (lf 548875)) (node (lf 15637749925) (lf 981879282806997036) (lf 15637749925) (lf 15637749925)) (node (lf 14966988943) (lf 9371927886321861476428) (lf 14966988943) (lf 14966988943)) (node (lf 2056395) (lf 7010438364923710062604) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 126452897726510) (lf 11476770955) (lf 11476770955)) (node (lf 3959873587) (lf 125351036895278) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 1080989262948466788) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 7674638246268285353998) (lf 2007267) (lf 2007267))) (node (node (lf 5838675991) (lf 1008908580172857402) (lf 5838675991) (lf 5838675991)) (node (lf 12550824107) (lf 837768494790950964) (lf 12550824107) (lf 12550824107)) (node (lf 6376087639) (lf 1022431474689376278) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 8560009908611962896406) (lf 3416479) (lf 3416479))) (node (node (lf 6509830161) (lf 1026943869269082208) (lf 6509830161) (lf 6509830161)) (node (lf 8486466154191170060422) (lf 1144034160575987766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 1130517868027969592) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 990893083829141536) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3375485) (lf 999900278654730296) (lf 1597603)) (node (lf 1417261) (lf 7896125292435443646508) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 8265123247394833252438) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177901) (lf 8191183108030599725068) (lf 16175177901) (lf 16175177901))) (node (node (lf 11611021453) (lf 963869285364187188) (lf 11611021453) (lf 11611021453)) (node (lf 11363464596172608782372) (lf 1008918473160097838) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804653068439) (lf 76972458213388) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523817079) (lf 990900779202691086) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410069) (lf 981896874993221639) (lf 3825410069) (lf 3825410069)) (node (lf 8523341871) (lf 8486484157588052852788) (lf 8523341871) (lf 8523341871)) (node (lf 53332690018337) (lf 1022424878290599968) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293461) (lf 8191147084731138834454) (lf 3293461) (lf 3293461))) (node (node (lf 1351717) (lf 1080989263955099748) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 7896125300132025040954) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 124809468690492) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 990906277968871456) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1237127) (lf 94566925844524) (lf 999913472794427452) (lf 1237127)) (node (lf 792728653582860428) (lf 8855419034664868462636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085556937) (lf 1035945570093285462) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958119) (lf 8191020979543525720078) (lf 1958119) (lf 1958119))) (node (node (lf 3288604689) (lf 98965107179572) (lf 3288604689) (lf 3288604689)) (node (lf 31339772796951) (lf 1144034160575987758) (lf 31339772796951) (lf 31339772796951)) (node (lf 103972048137830297584074776) (lf 1022418280012775438) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1693419988264484920) (lf 990879888884105236) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1794195) (lf 1008923973335646294) (lf 1794195) (lf 1794195)) (node (lf 13624713411) (lf 1080962874669400116) (lf 13624713411) (lf 13624713411)) (node (lf 15101305049) (lf 1022435873675477028) (lf 15101305049) (lf 15101305049)) (node (lf 3162407) (lf 8191210135125922136086) (lf 3162407) (lf 3162407))) (node (node (lf 8412490009117514285188) (lf 131950456012912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794251) (lf 8412697184591615311930) (lf 1794251) (lf 1794251)) (node (lf 132506789404901) (lf 1044959921273897028) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473755) (lf 990893084097576996) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646727) (lf 94566926450732) (lf 990910678431367236) (lf 1646727)) (node (lf 62125695688749) (lf 9372026947921477763116) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 1080983765390327898) (lf 14698569875) (lf 14698569875)) (node (lf 16175177905) (lf 720654009731645454) (lf 16175177905) (lf 16175177905))) (node (node (lf 3422724115) (lf 125351036895237) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 837768490630168628) (lf 66524279136297) (lf 66524279136297)) (node (lf 14967070931) (lf 81370504724500) (lf 14967070931) (lf 14967070931)) (node (lf 14093884494345342271550) (lf 990906277163565076) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14832279693) (lf 1026940568519524357) (lf 14832279693) (lf 14832279693)) (node (lf 1630279) (lf 1035940071326974006) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 96763667513392) (lf 1892579) (lf 1892579)) (node (lf 3408183) (lf 8191093047033168429088) (lf 3408183) (lf 3408183))) (node (node (lf 2751782949) (lf 94566053429292) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323533) (lf 9371981919621785370682) (lf 130306155323533) (lf 130306155323533)) (node (lf 909355) (lf 1022439175700070488) (lf 909355) (lf 909355)) (node (lf 3408231) (lf 8560118003799113007142) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1044931877553012784) (lf 1138821)) (node (lf 1400875) (lf 1080958476085542956) (lf 1400875) (lf 1400875)) (node (lf 14966907023) (lf 1008918474770874444) (lf 14966907023) (lf 14966907023)) (node (lf 1941613) (lf 7674566187574735667212) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 9060679726) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 139646432886830) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038389123694614) (lf 9372026979807314968678) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023635) (lf 7010591488410552565774) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546404981246148614) (lf 1035930175722176517) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094074925) (lf 8265060178308352278580) (lf 4094074925) (lf 4094074925)) (node (lf 15101321435) (lf 120956346195990) (lf 15101321435) (lf 15101321435)) (node (lf 3211529) (lf 8191093041535610290198) (lf 3211529) (lf 3211529))) (node (node (lf 1319057) (lf 1080987064797626464) (lf 1319057) (lf 1319057)) (node (lf 5973286983) (lf 123153356161078) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798886) (lf 1044959920468590648) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342661) (lf 972865486348320800) (lf 3342661) (lf 3342661)))) (node (node (node (lf 303109) (lf 3473789) (lf 7969930289725995352120) (lf 303109)) (node (lf 33538393350157) (lf 8855355984270085161004) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396644407632368042000) (lf 981902374564741206) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1080994217999302828) (lf 7969849200743446724620) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1171471) (lf 1008905281503756340) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 1144026463994478638) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 1022431474018287628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 8560262105793049591822) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155865) (lf 1035940073541779532) (lf 5973155865) (lf 5973155865)) (node (lf 12819308705) (lf 8412724202890844700724) (lf 12819308705) (lf 12819308705)) (node (lf 1585320401457315872) (lf 124809335013408) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359007) (lf 7969822184643240591382) (lf 3359007) (lf 3359007))) (node (node (lf 55528894341157) (lf 1144039658134208519) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 8486421110491804434490) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755017) (lf 1022424880303865918) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408215) (lf 8560262115688654241824) (lf 3408215) (lf 3408215)))) (node (node (node (lf 139271) (lf 94566925910060) (lf 1044957166320730172) (lf 139271)) (node (lf 1062944631225090188) (lf 8486511174787770613804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8855446076609772716176) (lf 8412724223781565628506) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856716849) (lf 6789077437138304417806) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715087) (lf 1144013270459334708) (lf 10805715087) (lf 10805715087)) (node (lf 65424767508519) (lf 123153356161070) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866687640) (lf 1022425976594284558) (lf 123159866687640) (lf 123159866687640)) (node (lf 2089211) (lf 747678906030800916) (lf 2089211) (lf 2089211))) (node (node (lf 14698373267) (lf 1035945571099918422) (lf 14698373267) (lf 14698373267)) (node (lf 1613893) (lf 963872580610506806) (lf 1613893) (lf 1613893)) (node (lf 15101304993) (lf 1022413883576811558) (lf 15101304993) (lf 15101304993)) (node (lf 3457325) (lf 8191246163922941165590) (lf 3457325) (lf 3457325))) (node (node (lf 30239724216359) (lf 139646433427461) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 9371927876426256826426) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080992019110461640) (lf 1022439174492110918) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375457) (lf 999889283538452516) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1646725) (lf 8925921326) (lf 8560226107782356140102) (lf 1646725)) (node (lf 91882494582086001678942224) (lf 963869282075574318) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5570600981) (lf 8855464099248444571744) (lf 5570600981) (lf 5570600981)) (node (lf 132506789224625) (lf 7969714093854136991758) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237139) (lf 126452897726518) (lf 1237139) (lf 1237139)) (node (lf 11511308765289616048152) (lf 1008905279020384308) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101305051) (lf 1022431474555158548) (lf 15101305051) (lf 15101305051)) (node (lf 17114718399) (lf 999920073488187412) (lf 17114718399) (lf 17114718399))) (node (node (lf 6375612439) (lf 1035947769988956250) (lf 6375612439) (lf 6375612439)) (node (lf 12027736542807803314182) (lf 981902372551442486) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731139018789) (lf 1022431476434206768) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227961) (lf 8191102054232423186464) (lf 3227961) (lf 3227961))) (node (node (lf 3288670245) (lf 7527082324569524437036) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 8043744298613848326220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13355938164704931299370) (lf 124809469722718) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3211625) (lf 1044926379994873894) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 548869) (lf 3359083) (lf 990906278371524646) (lf 548869)) (node (lf 7046897705) (lf 8486313016404165951532) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898083468) (lf 963882478497087564) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941675) (lf 6493893502061884063756) (lf 1941675) (lf 1941675))) (node (node (lf 1646745) (lf 117656670355502) (lf 8560262142076933308496) (lf 1646745)) (node (lf 16174686381) (lf 98964099989550) (lf 16174686381) (lf 16174686381)) (node (lf 186922480205844) (lf 9371981940512506298464) (lf 186922480205844) (lf 186922480205844)) (node (lf 974899) (lf 7010501416418004992014) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 8926462006) (lf 1220629) (lf 1220629)) (node (lf 11584834534455804051498) (lf 1144013269854765108) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332690034775) (lf 1044959918052671508) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089185) (lf 720658407778156566) (lf 2089185) (lf 2089185))) (node (node (lf 6375530511) (lf 1080983766396960858) (lf 6375530511) (lf 6375530511)) (node (lf 127007083520195) (lf 117655797940278) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307766132901) (lf 1044959919931719728) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440955) (lf 7969786161343779700768) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204359) (lf 3375481) (lf 990906279042613296) (lf 1204359)) (node (lf 3154468875) (lf 8043618180232095678508) (lf 3154468875) (lf 3154468875)) (node (lf 1071971074081079438) (lf 9371972922318135263308) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 893029) (lf 7010510422517748121612) (lf 893029) (lf 893029))) (node (node (lf 9887652990688889487364) (lf 98964972421172) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1482805) (lf 1026922976333217838) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 1022398488668962828) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 7231979438893234110478) (lf 1859795) (lf 1859795))) (node (node (lf 117657878806662) (lf 1080966174210916410) (lf 117657878806662) (lf 117657878806662)) (node (lf 69823216705591) (lf 8043744285419708792884) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070935) (lf 1022407286104293408) (lf 14967070935) (lf 14967070935)) (node (lf 3195149) (lf 8191102048734865047574) (lf 3195149) (lf 3195149))) (node (node (lf 2886000675) (lf 123154362990688) (lf 2886000675) (lf 2886000675)) (node (lf 5973352521) (lf 1144039658134208566) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394310) (lf 108858295500860) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293511) (lf 7674701306558673305632) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1613957) (lf 3408255) (lf 972881979022753852) (lf 1613957)) (node (lf 97318390292645) (lf 8412679162496524402732) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206733) (lf 1008923972329013334) (lf 15101206733) (lf 15101206733)) (node (lf 8523735143) (lf 990910674673270796) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973581) (lf 1035926879268028468) (lf 1140973581) (lf 1140973581)) (node (lf 1098979476296319140) (lf 117655797940270) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120901719) (lf 1044959917515800588) (lf 8120901719) (lf 8120901719)) (node (lf 7986667575) (lf 7010438369321756573716) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393365) (lf 112159246712908) (lf 12416393365) (lf 12416393365)) (node (lf 1515697) (lf 8486529193584326639668) (lf 1515697) (lf 1515697)) (node (lf 123710025212065) (lf 1022408385884373028) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277089) (lf 972859988790181910) (lf 3277089) (lf 3277089))) (node (node (lf 99517413499043) (lf 1144040757645852677) (lf 99517413499043) (lf 99517413499043)) (node (lf 5167996939) (lf 8265105217603160948794) (lf 5167996939) (lf 5167996939)) (node (lf 66527500738633) (lf 1130525565012131902) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227993) (lf 6789194542823244169252) (lf 3227993) (lf 3227993)))) (node (node (node (lf 335897) (lf 981879282806915079) (lf 990906279982137406) (lf 335897)) (node (lf 34637904994319) (lf 8855464070661142249516) (lf 34637904994319) (lf 34637904994319)) (node (lf 679955) (lf 8486529214475047567450) (lf 679955) (lf 679955)) (node (lf 13577312604388730732592) (lf 7969669057857863204878) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14026940557) (lf 112155286749191) (lf 14026940557) (lf 14026940557)) (node (lf 65424633159703) (lf 1144039658134208558) (lf 65424633159703) (lf 65424633159703)) (node (lf 190221820584018) (lf 1130525561790906382) (lf 190221820584018) (lf 190221820584018)) (node (lf 3113020) (lf 7010591491709087449108) (lf 3113020) (lf 3113020))) (node (node (lf 1810593) (lf 117655797940231) (lf 1810593) (lf 1810593)) (node (lf 125907571876035) (lf 1080966172666970166) (lf 125907571876035) (lf 125907571876035)) (node (lf 8302034753247350751392) (lf 1022424878693253158) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457327) (lf 8191327228716233981974) (lf 3457327) (lf 3457327))) (node (node (lf 88859811120682653817520134) (lf 837764092583591980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124496039062568972) (lf 9371954898024021098554) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1080992018976014504) (lf 124809335406672) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3514795) (lf 792724797909237798) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548871) (lf 3375473) (lf 855780690384879664) (lf 548871)) (node (lf 15637749927) (lf 837764092583657516) (lf 15637749927) (lf 15637749927)) (node (lf 14966988999) (lf 8486484170782192386124) (lf 14966988999) (lf 14966988999)) (node (lf 1958059) (lf 8190993956846249820172) (lf 1958059) (lf 1958059))) (node (node (lf 5033271307) (lf 123154362794030) (lf 1044956074325377112) (lf 5033271307)) (node (lf 1466419) (lf 117653515976750) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 8855473108646722584676) (lf 52232775721031) (lf 52232775721031)) (node (lf 1666396739890462770) (lf 8191102044336818536462) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 810731505810817156) (lf 139647037456438) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1414164371814629418) (lf 8264979113515059462196) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338135) (lf 124804636573718) (lf 6510338135) (lf 6510338135)) (node (lf 3227907) (lf 7969714098252183502870) (lf 3227907) (lf 3227907))) (node (node (lf 1288081174635397134) (lf 1144034161046044762) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 15503777987) (lf 1035947767908483126) (lf 15503777987) (lf 15503777987)) (node (lf 9003074085041039229092) (lf 1022424879901212728) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195197) (lf 7010591498306157215776) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1597579) (lf 3473785) (lf 999920075367235632) (lf 1597579)) (node (lf 12550758563) (lf 8855274919476792344620) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 1080976068808933452) (lf 1712209) (lf 1712209)) (node (lf 892973) (lf 7674638245168773726220) (lf 892973) (lf 892973))) (node (node (lf 11610988683) (lf 918833288956182580) (lf 11610988683) (lf 11610988683)) (node (lf 33538930286613) (lf 1144016568389681198) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415255) (lf 1022408384273760268) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547829) (lf 990896381156114446) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410071) (lf 1144016568389681159) (lf 3825410071) (lf 3825410071)) (node (lf 4228309039) (lf 963869284357554228) (lf 4228309039) (lf 4228309039)) (node (lf 1144037465621479638) (lf 87967574491168) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195157) (lf 7674638250666331865110) (lf 3195157) (lf 3195157))) (node (node (lf 11476983971) (lf 1035953267681312868) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 131949449314358) (lf 14027399367) (lf 14027399367)) (node (lf 9076870067985174806694) (lf 124809065988156) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260753) (lf 8560145022098342395936) (lf 3260753) (lf 3260753)))) (node (node (node (lf 319495) (lf 3539327) (lf 120959567183932) (lf 319495)) (node (lf 130304007577765) (lf 9371909854331165917228) (lf 130304007577765) (lf 130304007577765)) (node (lf 16175079633) (lf 1026938370838528086) (lf 16175079633) (lf 16175079633)) (node (lf 17114734831) (lf 666610814203101198) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731789) (lf 98964099989509) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296204436) (lf 1035947767908483118) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510288921) (lf 1022407284896333838) (lf 6510288921) (lf 6510288921)) (node (lf 139654554501334) (lf 720657308266528788) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 14564139161) (lf 1144026464598868044) (lf 14564139161) (lf 14564139161)) (node (lf 1597507) (lf 8855473082258443518004) (lf 1597507) (lf 1597507)) (node (lf 15101321425) (lf 124805576097828) (lf 15101321425) (lf 15101321425)) (node (lf 3260709) (lf 7674701301061115166742) (lf 3260709) (lf 3260709))) (node (node (lf 125906229469349) (lf 131949449314309) (lf 125906229469349) (lf 125906229469349)) (node (lf 14698520779) (lf 963872582892437562) (lf 14698520779) (lf 14698520779)) (node (lf 108807751456828358694338600) (lf 1022435875822960708) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359067) (lf 8560081973902582349860) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1187975) (lf 1080958477495304236) (lf 8560262132181328658494) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 1035922480349102124) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134467) (lf 8855473103149164445786) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856721) (lf 6125039686479826386958) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7674638256168252850316) (lf 119855827861558) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730988573316399126) (lf 131949449314350) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967087323) (lf 1022408384810631188) (lf 14967087323) (lf 14967087323)) (node (lf 1720444884563640382) (lf 999880487445430292) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805747853) (lf 1144031962157006934) (lf 10805747853) (lf 10805747853)) (node (lf 1026930679425286276) (lf 981896874993221686) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811075) (lf 124809335062566) (lf 811075) (lf 811075)) (node (lf 3309873) (lf 6789140497428692369440) (lf 3309873) (lf 3309873))) (node (node (lf 126455112851590) (lf 1026915279751725100) (lf 126455112851590) (lf 126455112851590)) (node (lf 114912724033677) (lf 9371972912422530613306) (lf 114912724033677) (lf 114912724033677)) (node (lf 892971) (lf 1044959922079203408) (lf 892971) (lf 892971)) (node (lf 3457381) (lf 828753594928267302) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 972874282441343024) (lf 286739)) (node (lf 12416589993) (lf 1008900880973873196) (lf 12416589993) (lf 12416589993)) (node (lf 14966939847) (lf 8412724216084984234060) (lf 14966939847) (lf 14966939847)) (node (lf 2056363) (lf 8191029985643268849676) (lf 2056363) (lf 2056363))) (node (node (lf 13624254603) (lf 131950321729582) (lf 13624254603) (lf 13624254603)) (node (lf 3691405331) (lf 126450682740782) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151174) (lf 9372026978707803340900) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007251) (lf 990888684574605326) (lf 2007251) (lf 2007251))) (node (node (lf 5838659603) (lf 1026922976333217797) (lf 5838659603) (lf 5838659603)) (node (lf 1126004372998078634) (lf 9371783757939645825076) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8523604059) (lf 1130517865746268182) (lf 8523604059) (lf 8523604059)) (node (lf 3514795) (lf 6789140491931134230550) (lf 3514795) (lf 3514795))) (node (node (lf 1297089471455625232) (lf 1026943869403299936) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1646665) (lf 1026943867054456886) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1022435875017654328) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 8191183119025716002848) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 990896383974686776) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 8043699245025388494892) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395921) (lf 8412697199984778100822) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676941) (lf 855760899175579660) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758505101) (lf 981883683739484212) (lf 13758505101) (lf 13758505101)) (node (lf 11363464596172608782356) (lf 1026932871938015278) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9076798002144061571270) (lf 124803965485068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 990906276760911886) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893717) (lf 981896878013235276) (lf 5972893717) (lf 5972893717)) (node (lf 17114325179) (lf 8855419039062914973748) (lf 17114325179) (lf 17114325179)) (node (lf 53332689952801) (lf 1022425977802244128) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162391) (lf 828744798835245078) (lf 3162391) (lf 3162391))) (node (node (lf 29140078338083) (lf 125353252028516) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564270277) (lf 8043699252721969889338) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498697) (lf 138003608223804) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424597) (lf 8191291205416773091360) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1368199) (lf 810742499852582956) (lf 120960775290940) (lf 1368199)) (node (lf 1062946280693907620) (lf 981879284820557868) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178579145) (lf 1080981566367072342) (lf 132505178579145) (lf 132505178579145)) (node (lf 2089199) (lf 5903633721598635327502) (lf 2089199) (lf 2089199))) (node (node (lf 5436088337) (lf 1144013269854748677) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930791) (lf 1026943867054456878) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622509721) (lf 78071969841166) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693419988264353848) (lf 8191075026037589147668) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1532043) (lf 1026938369496236039) (lf 1532043) (lf 1532043)) (node (lf 14161584323) (lf 9372026952319524274228) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961569) (lf 124809335046180) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227943) (lf 8560145016600784257046) (lf 3227943) (lf 3227943))) (node (node (lf 8412526037914533249156) (lf 1144046255204073477) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663115) (lf 8486484160886587736122) (lf 1663115) (lf 1663115)) (node (lf 128108608659657) (lf 1022431477910601798) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490139) (lf 8560118002699601379364) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1187973) (lf 1144008872278605868) (lf 999920076709412932) (lf 1187973)) (node (lf 62125695688745) (lf 1144008871808794668) (lf 62125695688745) (lf 62125695688745)) (node (lf 981902380672499858) (lf 9372026973210245202010) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507057660081) (lf 7010483402019495477262) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5570207763) (lf 125353251864630) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 918833285130797108) (lf 66524279136281) (lf 66524279136281)) (node (lf 14967070923) (lf 124804502355988) (lf 14967070923) (lf 14967070923)) (node (lf 17114783967) (lf 8191291198819703324692) (lf 17114783967) (lf 17114783967))) (node (node (lf 120957017686156) (lf 1026940570734198874) (lf 120957017686156) (lf 120957017686156)) (node (lf 56630687899719) (lf 1080976068271767606) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859779) (lf 124806381404208) (lf 1859779) (lf 1859779)) (node (lf 3424567) (lf 6494001599448057430048) (lf 3424567) (lf 3424567))) (node (node (lf 3288670247) (lf 1144008871808188460) (lf 3288670247) (lf 3288670247)) (node (lf 130306960629957) (lf 1080966173204283450) (lf 130306960629957) (lf 130306960629957)) (node (lf 811083) (lf 1130525566756962392) (lf 811083) (lf 811083)) (node (lf 3424615) (lf 855775192826740774) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 990896383437815856) (lf 1204357)) (node (lf 3154485291) (lf 94566053494828) (lf 3154485291) (lf 3154485291)) (node (lf 16040648847) (lf 9371954907919625748556) (lf 16040648847) (lf 16040648847)) (node (lf 7584194661) (lf 990879888347234316) (lf 7584194661) (lf 7584194661))) (node (node (lf 1400971) (lf 139646432821253) (lf 1400971) (lf 1400971)) (node (lf 12148170915) (lf 918836583665713198) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 1144040757646000230) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023603) (lf 8191183109130111352846) (lf 2023603) (lf 2023603))) (node (node (lf 118207768879251) (lf 1035930175722176519) (lf 118207768879251) (lf 118207768879251)) (node (lf 1423171021246464044) (lf 8486421107193269551156) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 140202833862875) (lf 124809334931478) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227913) (lf 747680005542428694) (lf 3227913) (lf 3227913))) (node (node (lf 1843361) (lf 1080987064931844192) (lf 1843361) (lf 1843361)) (node (lf 7047028807) (lf 1144037459110920246) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563297027211302) (lf 104460248924220) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162439) (lf 120957016965152) (lf 3162439) (lf 3162439)))) (node (node (node (lf 565253) (lf 3506557) (lf 8191291218610912624696) (lf 565253)) (node (lf 33538124849165) (lf 918828890037256236) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716465226405969936) (lf 9371927891819419615318) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1957999) (lf 990896381021896716) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 1008905279020367879) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025317) (lf 981902372551442478) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 1022435872064864268) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800663) (lf 999920073085534222) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268893333) (lf 1080976069681348684) (lf 10268893333) (lf 10268893333)) (node (lf 1564857) (lf 8486511179185817124916) (lf 1564857) (lf 1564857)) (node (lf 1585320401457250336) (lf 138003474546720) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408159) (lf 990893083158052886) (lf 3408159) (lf 3408159))) (node (node (lf 88253503491431971867082756) (lf 1144039658738401380) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638143177) (lf 8855355991966666555450) (lf 15638143177) (lf 15638143177)) (node (lf 66527500754985) (lf 972881979761164350) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424599) (lf 999920074293493792) (lf 3424599) (lf 3424599)))) (node (node (node (lf 204807) (lf 94561624227847) (lf 990899682912272446) (lf 204807)) (node (lf 1062946280693858444) (lf 8855446056262632734764) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 8486511200076538052698) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 675618013457858574) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456911) (lf 102263507337270) (lf 11879456911) (lf 11879456911)) (node (lf 65424767508503) (lf 1144037459110920238) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311374549144) (lf 1022431474152505358) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056411) (lf 7010510426915794632724) (lf 2056411) (lf 2056411))) (node (node (lf 14698373259) (lf 1080981567239487574) (lf 14698373259) (lf 14698373259)) (node (lf 6778593349) (lf 981886979388424246) (lf 6778593349) (lf 6778593349)) (node (lf 15101272273) (lf 1022418281623388198) (lf 15101272273) (lf 15101272273)) (node (lf 3522861) (lf 7969930271034297679894) (lf 3522861) (lf 3522861))) (node (node (lf 56628003282983) (lf 139646903238776) (lf 56628003282983) (lf 56628003282983)) (node (lf 59928820162629) (lf 8412724206189379584058) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110461608) (lf 1044959921408114758) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408225) (lf 990896382632509476) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1253521) (lf 102258474074117) (lf 8560262136579375169606) (lf 1253521)) (node (lf 11216124826914795094032) (lf 981883680853491758) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973254165) (lf 1026943868396666976) (lf 5973254165) (lf 5973254165)) (node (lf 16174948529) (lf 990879888481452046) (lf 16174948529) (lf 16174948529))) (node (node (lf 12013723795) (lf 131948911968261) (lf 12013723795) (lf 12013723795)) (node (lf 12416622761) (lf 1026919677798301748) (lf 12416622761) (lf 12416622761)) (node (lf 14832853197) (lf 1130517865612050452) (lf 14832853197) (lf 14832853197)) (node (lf 17114587327) (lf 1044956069761974292) (lf 17114587327) (lf 17114587327))) (node (node (lf 4228128783) (lf 1035947770123173978) (lf 4228128783) (lf 4228128783)) (node (lf 98531217821732469624815622) (lf 1008923970718318646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13134568226422340206660) (lf 1022435874480783408) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3277113) (lf 8560036935707285307424) (lf 3277113) (lf 3277113))) (node (node (lf 3825541157) (lf 7896017206044386557996) (lf 3825541157) (lf 3825541157)) (node (lf 8117504253868195217548) (lf 8265105227498765598796) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958125) (lf 138003609256030) (lf 1958125) (lf 1958125)) (node (lf 3228009) (lf 7969849215037097885734) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 90119) (lf 3391851) (lf 1044956070969933862) (lf 90119)) (node (lf 11342766245) (lf 8855247897879028072492) (lf 11342766245) (lf 11342766245)) (node (lf 14027415751) (lf 9371909871923351961676) (lf 14027415751) (lf 14027415751)) (node (lf 1958115) (lf 7010402336126691033100) (lf 1958115) (lf 1958115))) (node (node (lf 1646761) (lf 117656804573230) (lf 999920077514719312) (lf 1646761)) (node (lf 16174686377) (lf 1144013269854748718) (lf 16174686377) (lf 16174686377)) (node (lf 186922882859028) (lf 1080987063925211232) (lf 186922882859028) (lf 186922882859028)) (node (lf 811091) (lf 8191093037137563779086) (lf 811091) (lf 811091))) (node (node (lf 10182836929063844724740) (lf 139646432886789) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1414164371881812018) (lf 7527109350565335220276) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 69825498701915) (lf 1022405086409916438) (lf 69825498701915) (lf 69825498701915)) (node (lf 1974497) (lf 7010483406417541988374) (lf 1974497) (lf 1974497))) (node (node (lf 6375858199) (lf 119855693889626) (lf 6375858199) (lf 6375858199)) (node (lf 14430052551) (lf 1144031961552699446) (lf 14430052551) (lf 14430052551)) (node (lf 134705812644005) (lf 101161714024504) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473723) (lf 990888685782564896) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597575) (lf 3408249) (lf 8191291214212866113584) (lf 1597575)) (node (lf 11611234467) (lf 8264979109117012951084) (lf 11611234467) (lf 11611234467)) (node (lf 1071978771065159822) (lf 8855473095452583051340) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7315693645) (lf 792710504258076684) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797105876965343236) (lf 837768490630152197) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538930286643) (lf 1035930175722176558) (lf 33538930286643) (lf 33538930286643)) (node (lf 122610110881943) (lf 1022399588180606988) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 7305766415188206534670) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 102263507845178) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 8265105214304626065460) (lf 4228341807) (lf 4228341807)) (node (lf 140202699612375) (lf 1022408385615937568) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244301) (lf 6789194535126662774806) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 1144037459580928096) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 1080990361923141686) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394278) (lf 114355853721660) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342663) (lf 7969849211738563002400) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 3441023) (lf 120959030247484) (lf 1105927)) (node (lf 97318390292621) (lf 8486466138791496826924) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948557) (lf 9371954913417183887446) (lf 16174948557) (lf 16174948557)) (node (lf 7449927727) (lf 999920072951316492) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731791) (lf 1035926877187244039) (lf 2214731791) (lf 2214731791)) (node (lf 1098979476296319124) (lf 1144031961552699438) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769431) (lf 1022398488803180558) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783975) (lf 8191029990041315360788) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877013) (lf 1144026463994478597) (lf 14563877013) (lf 14563877013)) (node (lf 1515681) (lf 8855464075059188760628) (lf 1515681) (lf 1515681)) (node (lf 123710025179345) (lf 1022413883442593828) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178789) (lf 120956345876502) (lf 3178789) (lf 3178789))) (node (node (lf 125905692565667) (lf 1144040758115811430) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107521091) (lf 8412679170193105797178) (lf 6107521091) (lf 6107521091)) (node (lf 66527500738601) (lf 1044959920871243838) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277145) (lf 792723698397610020) (lf 3277145) (lf 3277145)))) (node (node (node (lf 598041) (lf 1008900883591462956) (lf 8191291221909447508030) (lf 598041)) (node (lf 25841409253391) (lf 1026915281094344748) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107619411) (lf 8855464095949909688410) (lf 6107619411) (lf 6107619411)) (node (lf 16175194345) (lf 990874390923231246) (lf 16175194345) (lf 16175194345))) (node (node (lf 11879587985) (lf 112159246352438) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855654) (lf 1080990361923141678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 190221820584010) (lf 1044959917650018318) (lf 190221820584010) (lf 190221820584010)) (node (lf 25502253116) (lf 990893083023835156) (lf 25502253116) (lf 25502253116))) (node (node (lf 1220749) (lf 117656804851798) (lf 1220749) (lf 1220749)) (node (lf 125907840311491) (lf 102262634922038) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 1022425978204897318) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 8560262110191096102934) (lf 3211569) (lf 3211569))) (node (node (lf 92370185240710) (lf 963864884029014060) (lf 92370185240710) (lf 92370185240710)) (node (lf 12249124497688531337228) (lf 8486529196882861523002) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909421) (lf 138003474939984) (lf 909421) (lf 909421)) (node (lf 3375461) (lf 990888686185218086) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 155659) (lf 3408241) (lf 882802288551755824) (lf 155659)) (node (lf 11879653541) (lf 918828887084285996) (lf 11879653541) (lf 11879653541)) (node (lf 16040730823) (lf 8855419052257054507084) (lf 16040730823) (lf 16040730823)) (node (lf 1859787) (lf 7010429357724455305228) (lf 1859787) (lf 1859787))) (node (node (lf 9597722763) (lf 125353251864622) (lf 8560289168072744091736) (lf 9597722763)) (node (lf 3691421747) (lf 119852807667758) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 1035953266674679908) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023669) (lf 792711603769704462) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 981886982274367546) (lf 1237015) (lf 1237015)) (node (lf 12819325107) (lf 8486340042399976734772) (lf 12819325107) (lf 12819325107)) (node (lf 8523620447) (lf 1022424877619511318) (lf 8523620447) (lf 8523620447)) (node (lf 3260675) (lf 990879889018322966) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 1144034160575987719) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 1080983764853276726) (lf 127008023044291) (lf 127008023044291)) (node (lf 8707908163813707907236) (lf 1022425979412856888) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244349) (lf 7674674284960909033504) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1335443) (lf 3187075) (lf 855785088431390776) (lf 1335443)) (node (lf 12550758539) (lf 837764096744439852) (lf 12550758539) (lf 12550758539)) (node (lf 53331750395977) (lf 9372026965513663807564) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177957) (lf 990888684440387596) (lf 16175177957) (lf 16175177957))) (node (node (lf 13758472331) (lf 918833289090400308) (lf 13758472331) (lf 13758472331)) (node (lf 31339638464533) (lf 963882476215304238) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631447) (lf 1022413881831981068) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443539636) (lf 8191210130727875624974) (lf 16443539636) (lf 16443539636))) (node (node (lf 5972893719) (lf 963882479369502796) (lf 5972893719) (lf 5972893719)) (node (lf 69823216672815) (lf 9371909858729212428340) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 124805307662368) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 7969786155846221561878) (lf 3227925) (lf 3227925))) (node (node (lf 12013887651) (lf 1080989263820882020) (lf 12013887651) (lf 12013887651)) (node (lf 14564270279) (lf 1144046255204073526) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 14764761148) (lf 1908841) (lf 1908841)) (node (lf 3342673) (lf 990899680899006496) (lf 3342673) (lf 3342673)))) (node (node (node (lf 581639) (lf 117656804573189) (lf 972891874627551292) (lf 581639)) (node (lf 130304007577741) (lf 8265123224305089069100) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206673) (lf 9371972927815693402198) (lf 15101206673) (lf 15101206673)) (node (lf 1974511) (lf 7010429358823966933006) (lf 1974511) (lf 1974511))) (node (node (lf 3288473613) (lf 98964972961844) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930803) (lf 1080983764853276718) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120901705) (lf 1022408384407977998) (lf 8120901705) (lf 8120901705)) (node (lf 66527500640313) (lf 7674566191972782178324) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7969822190145161576596) (lf 981902375437156438) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4765294659) (lf 1035926878395613236) (lf 4765294659) (lf 4765294659)) (node (lf 15101321377) (lf 1022421580024102948) (lf 15101321377) (lf 15101321377)) (node (lf 3309861) (lf 7969849206241004863510) (lf 3309861) (lf 3309861))) (node (node (lf 125906229502117) (lf 131950321795184) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980235) (lf 9371909862027747311674) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487591464) (lf 124809335308356) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391835) (lf 828752495416639524) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1253511) (lf 1080958476085460999) (lf 999920076306759742) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 9371981911925203976236) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 1035947769116541018) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 6493974567954688507918) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1204243) (lf 123154228576310) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1144046255204073518) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 1022413882368851988) (lf 14832853203) (lf 14832853203)) (node (lf 1720444884563509310) (lf 990896381558767636) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14832378005) (lf 1008926172224684122) (lf 14832378005) (lf 14832378005)) (node (lf 1026932878448541828) (lf 1008918473160097846) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811043) (lf 1044959919260631078) (lf 811043) (lf 811043)) (node (lf 3326257) (lf 738678303845810208) (lf 3326257) (lf 3326257))) (node (node (lf 126455045701766) (lf 1035922479140683820) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306960662733) (lf 8855473085556978401338) (lf 130306960662733) (lf 130306960662733)) (node (lf 909411) (lf 120960775381080) (lf 909411) (lf 909411)) (node (lf 3506533) (lf 7010591501604692099110) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 120958090706992) (lf 548883)) (node (lf 15637815465) (lf 1026915279751790636) (lf 15637815465) (lf 15637815465)) (node (lf 13624729743) (lf 8486511192379956658252) (lf 13624729743) (lf 13624729743)) (node (lf 1663147) (lf 6493974566855176880140) (lf 1663147) (lf 1663147))) (node (node (lf 1171595) (lf 131950455947310) (lf 1171595) (lf 1171595)) (node (lf 3959840803) (lf 131948911968302) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151126) (lf 1144039658134372452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007219) (lf 8191147080333092323342) (lf 2007219) (lf 2007219))) (node (node (lf 47832446984211) (lf 1026922978548154426) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094124085) (lf 7896125296833490157620) (lf 4094124085) (lf 4094124085)) (node (lf 8523604055) (lf 972859989528608790) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 738672806287671318) (lf 3383707) (lf 3383707))) (node (node (lf 1319065) (lf 1035951068523839584) (lf 1319065) (lf 1319065)) (node (lf 4899528773) (lf 1035951066443415606) (lf 4899528773) (lf 4899528773)) (node (lf 57731273252903) (lf 124809335210040) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 855771894291857440) (lf 3227973) (lf 3227973)))) (node (node (node (lf 106501) (lf 3416479) (lf 990899682509619256) (lf 106501)) (node (lf 33538393350181) (lf 8265060173910305767468) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192777) (lf 8486484176279750525014) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906676909) (lf 999876089398919180) (lf 15906676909) (lf 15906676909))) (node (node (lf 13758734477) (lf 981883680853491719) (lf 13758734477) (lf 13758734477)) (node (lf 101716973740197) (lf 1080976068271767598) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 1022424876948422668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 990910674807488526) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825475609) (lf 1008918475777507404) (lf 3825475609) (lf 3825475609)) (node (lf 17047216314) (lf 981883682867068980) (lf 17047216314) (lf 17047216314)) (node (lf 53332287299617) (lf 1022431475360464928) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211543) (lf 7010591492808599076886) (lf 3211543) (lf 3211543))) (node (node (lf 55528357404707) (lf 1144039658134208517) (lf 55528357404707) (lf 55528357404707)) (node (lf 15638012101) (lf 8265060181606887161914) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642343) (lf 127550328954940) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490133) (lf 990910676015448096) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1630343) (lf 810742494416699399) (lf 999917870841004092) (lf 1630343)) (node (lf 8707655931444491223180) (lf 9371927868729675431980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556881) (lf 9372026971011221946454) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974385) (lf 6124994650483552600078) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 1144013270325116980) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930775) (lf 1035951066443415598) (lf 34638441930775) (lf 34638441930775)) (node (lf 123159866687688) (lf 124804099702798) (lf 123159866687688) (lf 123159866687688)) (node (lf 13872496543862660726840) (lf 7010501419716539875348) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1794187) (lf 1026938371845161046) (lf 1794187) (lf 1794187)) (node (lf 14161600707) (lf 1144013269855305780) (lf 14161600707) (lf 14161600707)) (node (lf 15101305041) (lf 1022439172210409508) (lf 15101305041) (lf 15101305041)) (node (lf 3309863) (lf 990899680227917846) (lf 3309863) (lf 3309863))) (node (node (lf 8412526040113556504708) (lf 1144046255673950320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698504387) (lf 8855419042361449857082) (lf 14698504387) (lf 14698504387)) (node (lf 132506789388489) (lf 1022435875957178438) (lf 132506789388489) (lf 132506789388489)) (node (lf 3539291) (lf 855774093315112996) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1253509) (lf 1144008872412823596) (lf 7969930297422576746566) (lf 1253509)) (node (lf 62125695688721) (lf 98959670804526) (lf 62125695688721) (lf 62125695688721)) (node (lf 5973368901) (lf 1144034160576233562) (lf 5973368901) (lf 5973368901)) (node (lf 16175145169) (lf 7231844330904412749838) (lf 16175145169) (lf 16175145169))) (node (node (lf 10134659219) (lf 125351036895239) (lf 10134659219) (lf 10134659219)) (node (lf 11511025036863824265240) (lf 963869282075590708) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029675210) (lf 1022421578950361108) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783935) (lf 990910675210141716) (lf 17114783935) (lf 17114783935))) (node (node (lf 2214780943) (lf 1026940568519524359) (lf 2214780943) (lf 2214780943)) (node (lf 56630687883331) (lf 112158239719478) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859747) (lf 138000520937520) (lf 1859747) (lf 1859747)) (node (lf 3473719) (lf 6789149504627947126816) (lf 3473719) (lf 3473719))) (node (node (lf 3825541159) (lf 810742494550982700) (lf 3825541159) (lf 3825541159)) (node (lf 121509793800333) (lf 9372026955618059157562) (lf 121509793800333) (lf 121509793800333)) (node (lf 811051) (lf 1044959922616074328) (lf 811051) (lf 811051)) (node (lf 3457383) (lf 882796790993616934) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 8191210149419573297200) (lf 1335429)) (node (lf 3959791659) (lf 1144008871808253996) (lf 3959791659) (lf 3959791659)) (node (lf 16040845455) (lf 8486529206778466173004) (lf 16040845455) (lf 16040845455)) (node (lf 925805) (lf 8191075021639542636556) (lf 925805) (lf 925805))) (node (node (lf 1663115) (lf 139646903238702) (lf 1663115) (lf 1663115)) (node (lf 12148170899) (lf 963872580610506798) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 1144046255204139120) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056419) (lf 855761998687207438) (lf 2056419) (lf 2056419))) (node (node (lf 83573018345606) (lf 1080966172666970117) (lf 83573018345606) (lf 83573018345606)) (node (lf 1564735) (lf 8855355988668131672116) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1022439171270885398) (lf 15101321431) (lf 15101321431)) (node (lf 3260681) (lf 7010510428015306260502) (lf 3260681) (lf 3260681))) (node (node (lf 15100813457) (lf 123153356161029) (lf 15100813457) (lf 15100813457)) (node (lf 5436416069) (lf 1035953265466703926) (lf 5436416069) (lf 5436416069)) (node (lf 135805324288199) (lf 124807320944700) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211591) (lf 999887084515196960) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155205) (lf 3539325) (lf 990910677626060856) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 9371864818334892130348) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716473473078755344) (lf 8412724221582542372950) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7584211047) (lf 8191210129628363997196) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154239499) (lf 1008905281637974068) (lf 3154239499) (lf 3154239499)) (node (lf 134702591025301) (lf 1008923970718318638) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 124809334849548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800631) (lf 8560289127390813863950) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780631) (lf 1080976068271767559) (lf 10805780631) (lf 10805780631)) (node (lf 1564849) (lf 8855446060660679245876) (lf 1564849) (lf 1564849)) (node (lf 1585320401054597152) (lf 1022439171941974048) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522847) (lf 8191183113528157863958) (lf 3522847) (lf 3522847))) (node (node (lf 88255274414891845003001860) (lf 1080990363332509798) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 918836586618650682) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 1022435875420307518) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473751) (lf 1044956070567280672) (lf 3473751) (lf 3473751)))) (node (node (node (lf 335879) (lf 837764097616855084) (lf 8191237178713918963774) (lf 335879)) (node (lf 26941189349415) (lf 1008900882584829996) (lf 26941189349415) (lf 26941189349415)) (node (lf 712787) (lf 8855446081551400173658) (lf 712787) (lf 712787)) (node (lf 13577312605488510992464) (lf 7010438366023221690382) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940559) (lf 102263641554998) (lf 14026940559) (lf 14026940559)) (node (lf 34638307680279) (lf 1035953265466703918) (lf 34638307680279) (lf 34638307680279)) (node (lf 1008925627905540248) (lf 972855591482097678) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056379) (lf 990883187419037716) (lf 2056379) (lf 2056379))) (node (node (lf 119859250872458) (lf 1080981567373705302) (lf 119859250872458) (lf 119859250872458)) (node (lf 6778626117) (lf 1008908577555300406) (lf 6778626117) (lf 6778626117)) (node (lf 123709622460577) (lf 91266109374502) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359023) (lf 990906277297782806) (lf 3359023) (lf 3359023))) (node (node (lf 56628003266595) (lf 139646433427463) (lf 56628003266595) (lf 56628003266595)) (node (lf 44535388872717) (lf 8486511182484352008250) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 972891875365814352) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440993) (lf 8191210142822503530532) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1384593) (lf 102263507337262) (lf 999920076843630662) (lf 1384593)) (node (lf 11216124826914660876304) (lf 1008905279020367918) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 186922882973764) (lf 9371972933313251541088) (lf 186922882973764) (lf 186922882973764)) (node (lf 8892402629997261095088) (lf 8191075022739054264334) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161207443) (lf 131950321729590) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 1035926877187260468) (lf 12416622745) (lf 12416622745)) (node (lf 15101305037) (lf 1022435872601735188) (lf 15101305037) (lf 15101305037)) (node (lf 9408965512754617893054) (lf 6125039690877872898070) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6375612431) (lf 1080983764853276677) (lf 6375612431) (lf 6375612431)) (node (lf 12027736550504451858438) (lf 1026938369496236086) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13134568226422340206628) (lf 124809335144496) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3309881) (lf 792721499374354464) (lf 3309881) (lf 3309881))) (node (node (lf 7046766629) (lf 8043591158634331406380) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 8412679180088710447180) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941731) (lf 127558584336488) (lf 1941731) (lf 1941731)) (node (lf 3260777) (lf 990896382766727206) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 155655) (lf 3457387) (lf 828759092486406192) (lf 155655)) (node (lf 11879653543) (lf 810742498980167724) (lf 11879653543) (lf 11879653543)) (node (lf 14966989003) (lf 8265123241897275113548) (lf 14966989003) (lf 14966989003)) (node (lf 2056431) (lf 7674485122781442850828) (lf 2056431) (lf 2056431))) (node (node (lf 7379454317793767374980) (lf 119855693643822) (lf 1044956073788506192) (lf 7379454317793767374980)) (node (lf 16174686353) (lf 102258474139694) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 9372026976508780085344) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 747675607495917582) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 139646903238710) (lf 12147925139) (lf 12147925139)) (node (lf 1414164371881812010) (lf 7896044232040197341236) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 6510338139) (lf 1022413882503069718) (lf 6510338139) (lf 6510338139)) (node (lf 17047617760) (lf 7231844335302459260950) (lf 17047617760) (lf 17047617760))) (node (node (lf 6375858191) (lf 119855828107354) (lf 6375858191) (lf 6375858191)) (node (lf 127008023060679) (lf 1008926169741606966) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474179749) (lf 124806918275128) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506491) (lf 8191147090228696973344) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3424633) (lf 990910677089189936) (lf 1204363)) (node (lf 12550774955) (lf 8412553061706957799468) (lf 12550774955) (lf 12550774955)) (node (lf 1071978771065127054) (lf 1035940072535146572) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7315693613) (lf 7010555458514021908492) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 837768495663366196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579221) (lf 1080966172666970158) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 1022405085738827788) (lf 135804250415303) (lf 135804250415303)) (node (lf 1728691) (lf 7674701296663068655630) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 1144016568389681157) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705583) (lf 8486466143189543338036) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587355) (lf 1022413883174158368) (lf 17114587355) (lf 17114587355)) (node (lf 3293453) (lf 792716001816215574) (lf 3293453) (lf 3293453))) (node (node (lf 11476967587) (lf 1144037459715145824) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 126451891093558) (lf 7047159881) (lf 7047159881)) (node (lf 8781695141208057757862) (lf 124808529051708) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457357) (lf 990896382364074016) (lf 3457357) (lf 3457357)))) (node (node (node (lf 122887) (lf 3473791) (lf 999903577189630012) (lf 122887)) (node (lf 95119232770189) (lf 8855401020266358947884) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206729) (lf 8486529212276024311894) (lf 15101206729) (lf 15101206729)) (node (lf 8523735087) (lf 5534689832924518449166) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473615) (lf 1080962875541815348) (lf 3288473615) (lf 3288473615)) (node (lf 9002839869819446395028) (lf 1008926169741606958) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288969) (lf 1022399588314824718) (lf 6510288969) (lf 6510288969)) (node (lf 17114783959) (lf 6051252713483388846100) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416458905) (lf 1144026464464650316) (lf 12416458905) (lf 12416458905)) (node (lf 1450145) (lf 1026919679140855860) (lf 1450145) (lf 1450145)) (node (lf 15101321433) (lf 1022418281489170468) (lf 15101321433) (lf 15101321433)) (node (lf 3195173) (lf 999881586957058070) (lf 3195173) (lf 3195173))) (node (node (lf 125906229436579) (lf 1144040757645852679) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679563) (lf 8486466146488078221370) (lf 1679563) (lf 1679563)) (node (lf 66528037642281) (lf 1022425980218163268) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293529) (lf 7010555471708161441828) (lf 3293529) (lf 3293529)))) (node (node (node (lf 598057) (lf 1026915281966759980) (lf 990910678028714046) (lf 598057)) (node (lf 34637770711055) (lf 9371972904725949218860) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586579) (lf 1026940569861783642) (lf 6107586579) (lf 6107586579)) (node (lf 16175194321) (lf 8191029986742780477454) (lf 16175194321) (lf 16175194321))) (node (node (lf 14027071633) (lf 117656670355510) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855638) (lf 126451891093550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 190221619183690) (lf 1022405086275698708) (lf 190221619183690) (lf 190221619183690)) (node (lf 2089087) (lf 855765297222090772) (lf 2089087) (lf 2089087))) (node (node (lf 1810581) (lf 1144031962022789206) (lf 1810581) (lf 1810581)) (node (lf 918844288368394372) (lf 1144016568389681206) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827491) (lf 1022431475763118118) (lf 827491) (lf 827491)) (node (lf 3244337) (lf 999920073622405142) (lf 3244337) (lf 3244337))) (node (node (lf 1035920284480454790) (lf 981879282806931500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301381) (lf 8855464078357723643962) (lf 121510062301381) (lf 121510062301381)) (node (lf 893027) (lf 1022439175163199568) (lf 893027) (lf 893027)) (node (lf 3391845) (lf 8191147093527231856678) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3441009) (lf 891809487940714544) (lf 286731)) (node (lf 12416524453) (lf 963864884029079596) (lf 12416524453) (lf 12416524453)) (node (lf 14027382927) (lf 981896877006602316) (lf 14027382927) (lf 14027382927)) (node (lf 1859755) (lf 6789077436038792790028) (lf 1859755) (lf 1859755))) (node (node (lf 1155211) (lf 126452763508782) (lf 1044957174105440350) (lf 1155211)) (node (lf 3959857203) (lf 123151745204270) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 9371981942711529554020) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056437) (lf 7010555459613533536270) (lf 2056437) (lf 2056437))) (node (node (lf 3691192343) (lf 1008908580038639674) (lf 3691192343) (lf 3691192343)) (node (lf 12819325099) (lf 8855274923874838855732) (lf 12819325099) (lf 12819325099)) (node (lf 69825364451415) (lf 1022425977131155478) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293443) (lf 8191075027137100775446) (lf 3293443) (lf 3293443))) (node (node (lf 6509830169) (lf 1144034161180262490) (lf 6509830169) (lf 6509830169)) (node (lf 15503909063) (lf 119854821228598) (lf 15503909063) (lf 15503909063)) (node (lf 9003056068993060733092) (lf 1022431476971077688) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3350935) (lf 7969822190140798730272) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3219847) (lf 120958627577912) (lf 1597587)) (node (lf 837764100167843978) (lf 9371783753541599313964) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62127843418185) (lf 1144026463994839116) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177933) (lf 8191147079233580695564) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552835723) (lf 963869285229969460) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538661720085) (lf 981896874993221678) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 1022418279878557708) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 8560145012202737745934) (lf 2023543) (lf 2023543))) (node (node (lf 2214797333) (lf 963882479503720524) (lf 2214797333) (lf 2214797333)) (node (lf 8523341879) (lf 8265123228703135580212) (lf 8523341879) (lf 8523341879)) (node (lf 53332690018385) (lf 137999447195680) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277077) (lf 990888685111476246) (lf 3277077) (lf 3277077))) (node (node (lf 8338730055520019054755) (lf 1080989262411497479) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 139646433427510) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243941) (lf 122052435230780) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375445) (lf 7969930276531855818784) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1171591) (lf 139647037456389) (lf 120960238354492) (lf 1171591)) (node (lf 130303739076749) (lf 8412697176895033917484) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948497) (lf 8855473100950141190230) (lf 16174948497) (lf 16174948497)) (node (lf 17114718439) (lf 990873291411587086) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 98964099989511) (lf 5435957261) (lf 5435957261)) (node (lf 31339772796967) (lf 119854821228590) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 1022413881966198798) (lf 8120901657) (lf 8120901657)) (node (lf 1693419988264484952) (lf 7969714097152671875092) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1532051) (lf 1008923973201428566) (lf 1532051) (lf 1532051)) (node (lf 13356277955) (lf 9371981916323250487348) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961617) (lf 1022424878559035428) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326245) (lf 990896381692985366) (lf 3326245) (lf 3326245))) (node (node (lf 6641602578041397330052) (lf 131949449314311) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 8265123232001670463546) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205353373736) (lf 1022439174357893188) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440987) (lf 7010591500505180471332) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384583) (lf 1080958477629521964) (lf 990906280384790596) (lf 1384583)) (node (lf 1450033) (lf 1080958476622889004) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 9371981937213971415130) (lf 14698569923) (lf 14698569923)) (node (lf 16175177937) (lf 6789122473134578204686) (lf 16175177937) (lf 16175177937))) (node (node (lf 1543675923) (lf 123154362794038) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136309) (lf 139646433427502) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853195) (lf 1022418280415428628) (lf 14832853195) (lf 14832853195)) (node (lf 1720444884026638398) (lf 7969930269934786052116) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14832377997) (lf 1008926172358901850) (lf 14832377997) (lf 14832377997)) (node (lf 1026932878649892996) (lf 1026932871938015286) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876195) (lf 1022418282294476848) (lf 1876195) (lf 1876195)) (node (lf 3424565) (lf 7010501426313609642016) (lf 3424565) (lf 3424565))) (node (node (lf 1384489) (lf 1080958476085477420) (lf 1384489) (lf 1384489)) (node (lf 121510062301325) (lf 1035930176930496570) (lf 121510062301325) (lf 121510062301325)) (node (lf 909387) (lf 124809335472216) (lf 909387) (lf 909387)) (node (lf 3359079) (lf 990893084231794726) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 999895880608219184) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 1035922479140749356) (lf 15637881001) (lf 15637881001)) (node (lf 14966939791) (lf 8855446073854818779212) (lf 14966939791) (lf 14966939791)) (node (lf 9224444023323630321834) (lf 7010483400919983849484) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476787339) (lf 8926461998) (lf 11476787339) (lf 11476787339)) (node (lf 3959840787) (lf 8053506094) (lf 3959840787) (lf 3959840787)) (node (lf 103367511405016791359471638) (lf 1080990362460094566) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023651) (lf 828740400788733966) (lf 2023651) (lf 2023651))) (node (node (lf 5838921751) (lf 1026922976333217799) (lf 5838921751) (lf 5838921751)) (node (lf 4094124077) (lf 8043699249423435006004) (lf 4094124077) (lf 4094124077)) (node (lf 123710025195735) (lf 1022435872735952918) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178761) (lf 7010501420816051503126) (lf 3178761) (lf 3178761))) (node (node (lf 15100813465) (lf 1035951068658057312) (lf 15100813465) (lf 15100813465)) (node (lf 5436416071) (lf 1080987063388209206) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798918) (lf 1130525564609478712) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293509) (lf 936836688792485920) (lf 3293509) (lf 3293509)))) (node (node (node (lf 172037) (lf 3441021) (lf 8191237175415384080440) (lf 172037)) (node (lf 26941055082509) (lf 8412634126500250615852) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078755400) (lf 8855419057754612645974) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 15906480301) (lf 7231979437793722482700) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 981883683873701940) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740181) (lf 112158239719470) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 1022425976460066828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 8191327224318187470862) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972959257) (lf 1026932871938015239) (lf 5972959257) (lf 5972959257)) (node (lf 12819308721) (lf 9371927873127721943092) (lf 12819308721) (lf 12819308721)) (node (lf 1585320401457315920) (lf 1022435873407041568) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277079) (lf 7674674279463350894614) (lf 3277079) (lf 3277079))) (node (node (lf 29140078370853) (lf 1144039658604183652) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564335817) (lf 8412634134196832010298) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243881) (lf 127558583386172) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359063) (lf 8191327234213792120864) (lf 3359063) (lf 3359063)))) (node (node (node (lf 57349) (lf 94561624227845) (lf 122060555403324) (lf 57349)) (node (lf 1062946280693907596) (lf 8412724198492798189612) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178579089) (lf 1144031961552978006) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856913489) (lf 6493929531958414721038) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731956877) (lf 1144013269854748679) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 1080987063388209198) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008925627905540248) (lf 1022424877082640398) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1693419987324829752) (lf 990882087907393556) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 1794235) (lf 1035945570965700694) (lf 1794235) (lf 1794235)) (node (lf 8338874188302428700867) (lf 918836583665713206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890896033) (lf 1044959919126413348) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326247) (lf 8191237156723686408214) (lf 3326247) (lf 3326247))) (node (node (lf 1368103) (lf 1144046255808168048) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 981886981401952314) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 124809335324742) (lf 132506789388457) (lf 132506789388457)) (node (lf 3318163) (lf 120957285400612) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384581) (lf 98964972404782) (lf 990906280519008326) (lf 1384581)) (node (lf 11215841098488869093392) (lf 837768490630152238) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973368853) (lf 8486529217773582450784) (lf 5973368853) (lf 5973368853)) (node (lf 16175145137) (lf 7674566188674247294990) (lf 16175145137) (lf 16175145137))) (node (node (lf 1220755) (lf 126452763508790) (lf 1220755) (lf 1220755)) (node (lf 11511308765289750364184) (lf 981883680853508148) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 123709890977997) (lf 1022424877485293588) (lf 123709890977997) (lf 123709890977997)) (node (lf 17114718431) (lf 8191327227616722354196) (lf 17114718431) (lf 17114718431))) (node (node (lf 4228128791) (lf 1026940570868416602) (lf 4228128791) (lf 4228128791)) (node (lf 12027664485213765386246) (lf 1144026463994478646) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876069) (lf 1022424879364341808) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 7010510433512864399392) (lf 3506487) (lf 3506487))) (node (node (lf 7046766631) (lf 6862999537914772619308) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629901) (lf 1144016568390189114) (lf 130306960629901) (lf 130306960629901)) (node (lf 614443) (lf 122060555444318) (lf 614443) (lf 614443)) (node (lf 3178857) (lf 120957419618342) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597573) (lf 3539315) (lf 7674737344151785357360) (lf 1597573)) (node (lf 3154468899) (lf 7527109346167288709164) (lf 3154468899) (lf 3154468899)) (node (lf 1071978771065159878) (lf 8855464088253328293964) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7584194637) (lf 7010501415318493364236) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 139646432821255) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 981886979388424238) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 16845135932) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 120955809005582) (lf 2056403) (lf 2056403))) (node (node (lf 963853893275631750) (lf 1080966174076698682) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638576148527) (lf 918833288083767348) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862871) (lf 1130525562327777302) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293449) (lf 7305658333195195957270) (lf 3293449) (lf 3293449))) (node (node (lf 2617548835) (lf 123154228772960) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 1080989262411497526) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 107758783856700) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227975) (lf 1044923081459990560) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1220741) (lf 3359103) (lf 8191327247407931654200) (lf 1220741)) (node (lf 90673421184014633310388236) (lf 8043744281021662281772) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12396716473473078722576) (lf 8486511197877514797142) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523751535) (lf 7674728317161321299980) (lf 8523751535) (lf 8523751535))) (node (node (lf 79174434898054) (lf 1026919680013271092) (lf 79174434898054) (lf 79174434898054)) (node (lf 134702322458773) (lf 1026938369496236078) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 1022439170599796748) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 5903633724897170210836) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393367) (lf 1080976069815566412) (lf 12416393367) (lf 12416393367)) (node (lf 1564833) (lf 1008905280631341108) (lf 1564833) (lf 1564833)) (node (lf 123710025212121) (lf 1130525562998865952) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211553) (lf 8560117995003019984918) (lf 3211553) (lf 3211553))) (node (node (lf 95119098552483) (lf 126452763656294) (lf 95119098552483) (lf 95119098552483)) (node (lf 5167996995) (lf 9371864826031473524794) (lf 5167996995) (lf 5167996995)) (node (lf 62129454227529) (lf 120959030550590) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490135) (lf 8560289137286418513952) (lf 3490135) (lf 3490135)))) (node (node (node (lf 335889) (lf 918828887084204039) (lf 7969885257028256448574) (lf 335889)) (node (lf 34637904994343) (lf 9371954890327439704108) (lf 34637904994343) (lf 34637904994343)) (node (lf 745555) (lf 1008926171352268890) (lf 745555) (lf 745555)) (node (lf 13577312605488510992432) (lf 7231799294908138962958) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715085) (lf 112155286749189) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 1080989262411497518) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159866572952) (lf 1022435872199081998) (lf 123159866572952) (lf 123159866572952)) (node (lf 3113068) (lf 792714902304587796) (lf 3113068) (lf 3113068))) (node (node (lf 1319061) (lf 117655797940229) (lf 1319061) (lf 1319061)) (node (lf 97926681079912863791333380) (lf 1026922976333217846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101272225) (lf 124805710315558) (lf 15101272225) (lf 15101272225)) (node (lf 3408175) (lf 8191291199919214952470) (lf 3408175) (lf 3408175))) (node (node (lf 56628540203047) (lf 139647037456504) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124497688531386436) (lf 8855446063959214129210) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1049465172316979368) (lf 1022435876628267088) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473761) (lf 1044956070835716132) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1646737) (lf 102258474074119) (lf 990910679236673616) (lf 1646737)) (node (lf 11879686313) (lf 1035926877187244078) (lf 11879686313) (lf 11879686313)) (node (lf 186922882973716) (lf 8855473106447699329120) (lf 186922882973716) (lf 186922882973716)) (node (lf 974947) (lf 8560009904213916385294) (lf 974947) (lf 974947))) (node (node (lf 1466515) (lf 131948911968263) (lf 1466515) (lf 1466515)) (node (lf 101716906541208) (lf 1080962874132054068) (lf 101716906541208) (lf 101716906541208)) (node (lf 123160135155916) (lf 124809334915092) (lf 123160135155916) (lf 123160135155916)) (node (lf 17114734817) (lf 6493974572352735019030) (lf 17114734817) (lf 17114734817))) (node (node (lf 6375858209) (lf 1080983766262743130) (lf 6375858209) (lf 6375858209)) (node (lf 12027736550504384708614) (lf 1035945568885194806) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13134568224772871192612) (lf 1022439173015715888) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3359035) (lf 7010555469509138186272) (lf 3359035) (lf 3359035))) (node (node (lf 3825606697) (lf 8264952087519248678956) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132620) (lf 8486466156383682871372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056429) (lf 1044959923018727518) (lf 2056429) (lf 2056429)) (node (lf 3309929) (lf 8191210143922015158310) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p32855 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a43dd45cd81d2021a265c7910f1112ee40987f488c30c8c88940a189762d548af8b1101422d443188a07062e08748c6883110821dfc1948306814312ec5aa84610142144c59a446189762d5431f915f1622118419486ee88c3186489040a189762d5430085ff231a0284503863116a21c1c31f9153165611a428b84f909e906d641f877f0dd61a0c18140a189762d548af8b11043a0c5c8c6883710521ecc41c88130f4e1fac30c88cf119646542f785ed0c7e190c5a8862f0c5a2c7c5a3835d07be15ec2bf83e3019e0e940fe81b5014217343fd87ff10421f5c3d4871f0e1e10fc03484cb08fa11842318016a32b20c4420877f09762d548af8b11232a1a0c1948302a32b20fc25d8b5522be2c4419486eaa2a720c4420883f09762d54419c6bb0a2a1ba225dd153166a149c25d8b1122a62cd430c86030c0217fc8ca8317140e18d431886370e062d1c5a88b1f167e159c218918d107220cc40988350fd61e9c40887db233e13d40b4835d07be15fc2f781b10cc209bc128519f88d22cac8cec50b218146568ca8b00a3371f6c29c519585220c848ca51978d86433a8cad18d23270c148c8d0cb1061454e8a984bb1622463441888410f961dfc41b8829103246445038317043a464c58f8633168e159c8ca91970a0214a4595919988ca138a8cbc5ff0bf61bf435786c716022cac14884650d15465618e8306a327463441888410f96463a8c8d18d106221043e58637163e463e1e0910ea31b186436f518988ca140c270510f8a0e139225dd189166a443c2948b2b08ca12ec30c911f09c5462e89a8616a313443c8af852716a9461e35c86430dd1461608b82eaa26f1f8489b515fa2be2a0a8c1c445084546061e383f8a2ff0ed4043515f89760cc48af517d83be09b238ec71d00d145ee3a0877990421de23bec7d70ef945e62328494900f18fc37445f9900e17e28bbc63107a2453a388c711106545d631491208e2b1c5441886e0a2e70f0484b51718e062d528b7c61d22db1f8488f9136a2d7110c2b151678c6e459a8b4c22722cf02d412b511fa23e1f2a8b1c8410f9544de27284e30bde44da8b0d12122c9443e25d8157166a1f848b191610c761bbc88751618976055c59a87e122c6458436e88d1160245945aa86fd0d8e2cac8ac81171ea1459635e86ec8fc320fc42187150e2220c43e6915c8e271c4c3f0516395060cac580510580d2441417c5161863a12ec1998b551506457e32386ef107e210c38a871110621f340ab8b3522bb13948adc5e90dbd456607c8122a2af130424a44d985da09bc1a444d589aa020c26c44bb89762cac0ab85111669455636e9154897712ec5aa86c70a021b74329915586661bf28a9c703167d12ee2898157166912d625d86990969454632386bd065a1baa8a7c64d0c2d45361e983cf0065452e36f9125228d45261c78429083e037405f51478d72190c375459b8ad2166a8a2c5710ca20e3c36485aaa2870f1c8955141841608142c541e78ae215d40f34805900a1ba2401c715100617e284cc56f0d2a426486b820b0b151f4e38987d2a27f20d43e6513d879a0f2401950c58dd243143e6513b8b5e166289cc7f3108944de34086e8a26b15cc2ba8032a267204c3d351318cbe44be4198835101944b684a880a8ebb188488d865f0eba2104405512b8c6e43aa894c63f0dd5449e2b7863521d54496884883ea2471bac890c83f223f1c5488ec8310dbd1d863b087f390521fca88dc21b04e209a23dec7f510261ef288cc5f90fa2204c40351178506094a88ac0b504b1444e1488302a2230884148830aa21f194c5aa510d88d213d2885c7cb22132104418476390261d8a883c0f5021544163bd871d90121c72165c041040a06940e942c185821a54165431385320c4a881c69b0d4e12ca880c49b09461aa287fc03f0286021a87ec6ab058943ee0d281d0a1f30b1416086ab0422177a87bc317215d43d6029822503cd43ce87586170db60572878c207040a094a877c1ab045d104e20990ed0722102c1a783f8a1db0ea41d583f8a1d71b741138616a1d319441e38616a1cf07fc17a50e589e6185a871c82f0ec9438602a83af010d437e2b886d90d8a1aa286ec15f0591436e1dc86750bc11d1e4178746a1af081486b50d986720d0480550d780a606940f4400180220014000806906ee1c5c3cdc82d0f351e0622880868e770c2c0c58781106a1cea372c77f0f0e1c5438988310fa613942f486e4a1ab089c0b48258a1a71af419786f0a1a30ee404350cfa19e1b9441887150efe205418185f50d15433e2f385eb0d160c0c866c81910521e0a865c8410efd432614886bd061642cc37550bfa17e14da863c8410fb143163888842a1870a6416450c1898214da2c4c56f0b1142fe84a87d8a17b0d9401950bb8db611a429183d109e942de31590b6a17320fc38a8831212542de18c86e0a15f42bc38a883121521e0438890b590861bbc2f286e0a167210c858c8350f0142be3bf883f215b0c1434186eca1570a3c18150a9860e17ac37050a78dba0c4a852c3b50bc1428e3e587cd0e2a1c44418884321431b7c2f286e8a13b088484e84e2a13f14b4383509d8d120c2a402c5f9108620d4402509b85220c2284cc29f03d1425e22f84e0a12b210441f50938c561b7a848c45f09c5176e35e832f0dd917662ec80850bb5) (ReplayFast.packedGroup 6 0xffa851d21321461384421924ea4a71f6c3ec8711212a4282928d09509c2493e2f786e8a49b16b41b885a2a48f168c2d485fb2282491c0f2524b8b5a12fc3675249a24a1b823dac7b51075491e0d2858aa48b0c548c9d1930dc120563df8814a487193c36283ad0776168a920c64f0d8a16ac2d1820b0bc548fe10581e4a47b20ec36f523b8616086430b52398f1e01a291bc097084548d636792338fde208a918c7d3102948be04a80bea45b1c44412522b81f248a609f811ca44f16c43685225842e17828cdd2132335488e2649213104a1b4a7dccfb91eca05dc83552218e321dac13d521f8b62446e312911aa43b0734161521b908644fc8b95219a2161b8290bc62b0dc1485627d83f8a42744fc388915ca4231304907c45d08f9483608c87330e19482e22183c7083d48261e091888fdb1ed43f652078c521b7a8fdc3d123f54816314911f2401480e2648536a40311948ffc3c109c147f627b84f4a3f713e427a51f9842a1772140c28104fe021a8fbc31d06662d8c8f3c3150dc2464485551df81f204728e9c62b2295473626486cea3831c643b5827ca36f12d4259846d0239452628b846909e9446e1ae857aa22b1314367511184420c2a864c56f0b12163434786ab041a185c12181cea13b08542f0484181762102210c609084142662d88b9e90830264386483589861b3a417c651229120b601a91b690530c9484e4097809e025a413c56f23bd1ef62b487bc8feb0c843fa475d84e21d72209c0550825208619190c8903f15a48f3481d8ad2470240dc6312399204e31891d29023014c84c48098c82446a3fec63722291fee18f91108af7159c2bd4105806e04122cbc5690b2d06f601c81bc837700e40dd435f80760d7a053c035014d028e01a80a2814b00d405240a9806a02a208cc0490231078e02581e283c3012c0f04379809a0de21bdc04d06f50dde026837686ff01341bf437d809a0df22ccc5690b311ec641a87b08fcf20d43f3471f90821c7a3f7c8410fdd1ede42087b68e73210439c40179012005a3a5c8090e951f8e40487fc8ed320243b447ab90121eaa3d0c8090f411c2e410870a8f3f20843fd479590421e523a9c8210ea51cb6410872c8f2320843cf475b8f221d6a39ec7910e791efe3f187be8f6b1f8c3da45f9902617e2400c81310211fa641488268edf20a43b747b390521eca3ccc8290fd11e3e3c787988fff1e3c40047c98f1e1f223d6c78f0f591e963c787a48faf1f5c3ff476b8fae1daa3aac7d70ea91d363eb874c8f1720bc3c54099905a02623a8c82d0ea11a2e40f868a902b2074345472190361a2a38fc8150d1501a639080688e331c7c03447178e3201a2386c71700d1005e38680168e171c2c00b513b8c7a15a489d51f58a260ca41828689060e17dc34185f10de21f3642188350f9a13a22bec5670af915fe2b3857ea36701448d951c38ae2470a8eec44523b945a631b9168a18f1b6c86348cf8a4e233a8a0c56f2281441e01f9106a2b301448ac43138dba0c4a87dc20521f5436e10b90da83cb014c0f241e980a607a20f6c05303d90e4602a83908dfb1b6437e41eb80a607aa0e8c04103a113d636d84f4835f15d40d743578ae60d5a2d5c5710b55047e028811e82470144091412180a2048205fc04f017d02de01e80b6821700fc085411d80a204722c5c56f0b15163e2b7858e8b5315c42d445a78ae2169a2d2c5710b49168e2b885a2839f01040e741d38082074a0eac04103a90da6021836886cf010c1b3436d80860db21b5c04306d50dbe021836e8b1b15bc2c645918ade16420f3c05303cd1c26198851523c102663848016812f02fc04b80990c2d47ce03481050e561c628f8c3910ae60d5435451ef8c1e08b411586a923db11ac2368032a3d73f8c80382d71e4d47a60b9808f016d412e82585951fed479e3218598a3cb189c0dc823ca3c7015425a51e18c8a1ae437851df8aea183c0e98254a3bb19348edc3c7084947662b486450d8247628ebc32723ad47660ef8598a3af191c0da47618ec209a28eac6230dc1474e141822704a91dce08b88290ee60b9a7e0cfcd1e2a0b5c7e0475990261d628e8c03f008233cc6a582ad1b0d42ae11090aaa213075c1378268836b1b8488481b48eff143c37447158e2a1dfa24ec49d0d51473e110831f06054736141825aa39700fc02090c2a3931d8c3c250cda19a1a2a8e3c1b91a9547160f88d6ca36f01a48db80a8a38719242d247eb90261faa8e0c6430b2d1c6e410871b00d146fe21f918da31a01a28dec7e9105220da871c13f010d1cce4168732902f20d440b868a8e5720bc39547238e46438c13e51bb862a28928dcca09062a28ba8dbd1a50e311f0e3e18821236b1d040c951b3828204728d8c7790ecd46be42291ad90521dca40cc82910321a2a8d5c8210f8546a635c8643084a108c28083710de244e42cb51a789761e123dec6bf09261ef42cb51a5905e1c8a8d1c14901ca021a8d0c317062a214a8cfc0e7010d46561ac847c932326444c98086a31b1c6c41087a88e9320843a45185936e26ec043515f81ba021a8a9c14b010d444e1438285010d4436183878909d1431e1e8910c919f1b6c32983d10dfa1a6427a48cb844a00ca41fc2a1053e44f23fac2910616138c3c4c7890f221f523e5c32322c91eee29d90c70f951e9e36191848e1f)) (q (ReplayFast.packedGroup 6 0x4c1e27e83f8a60b1fa44225303833e06ea97cc24903a14ac668182af1aad28e6311862b14850a4e14984fb085a4ac419786bd0bb6210c38892f914724b1c903828d0bce300422e8816a5f3148c1494a3994721b7a958c293256213ec6168629085a13e429192f924d21ee2980c37109314bfe09e8120a5fb194430b5297851a4a5a958c52725614bee3898538a5db13049769156a5f3321c9488c54a5ef117495752f5898214e2979c625259d4bc61aa847287c70f041f152ef8d621bb28f7d1ef214d4bb629c87b70fb14bae34085ef09c14ba614682e6a5cf1ac496352dd8faa1f4c265884925b94b9632886c9071e168a971c3bb0bc54b861468818a5bf0cc437652dd86521bbc37685f10d060c2a96bc33125ad4b6e22f926ca5b30c5485552d78c8e1bba96ac6b310314b4e1929110a54b18a495252d18c4618ac53152cf86ba15fa86ac1cd059128e63148b1d0c3218a4311862b1472307c0e690d4a59b0a648f78312a597077c3d352c9a29a185a90ec6ab24394b1e36f91250dd94b16020803f05814b0e36486a8a583110c95fc3c724bb194492e52bd8d56162295dc5f309c14ae62d691d8a56f1b0435b8c96a56b132c41e86de8527150414952b38d7a1adc64e52b18a420a4a957c11709861252947c291251d4ab6261847ca557130c8bc52a98d861adc62952a7839a162a149c2930e0d4a963158a38a54744e48ec52978ad21b0440c52958fc21bb2945c5ad0b494a261908291061617dc8874293852613fa4bec1171e990a4e37d86f7085a0a4c62e8c71099225f2943c21d062e426a4c0c7e90da525f635b897d13020f5c9438bd52512260c4bf86e30dbe0c5c18a86190c4629445998c65016a1aac0e6859104b2096c1b2822504520d0c019829d05854a1e35b897d13020f5c94386df251320dc41d87e90e264a243695287930625fc311862b18ca29441139127107e429a149c42d05264a1c57586b708be0a449454293885a14a494b9295085a117c35b922309920bbc179829309c54a862f386de85271f3c3e987b3107611fc37186df0bce18ac40c831b05264a7e3c6872d02094a5635b8c412426045c2619294a52f321462981170d86130494b529d8e3e20c294dc2910f4d4a66042808109bd4a5e90992958f7245e27fdc1ed1ff54a4e35b9222902b205424a5291822e1b0c8abc45d22ad4a3e1468b0ea51b045c8bc528b8fea138c2fa9230a5130bc417992030a721b3c0c883a523194a1e110845f0fe949be30a8256a4c7045c3619178a4b71b9418251f7828204828c5c32b06422a9a863c20903d542660ad8159061e462a6fbd10b09c92e960e687fc96e7194c37e4a9580f6116247fc299058910b692d842d0d2623fc8fd88ff085a1a4c92d8a9516c70f4427a4a95885a1a3492d8b9716c614345d686530dfa142c5c088ff07a2240427d815517562a545b9882f099218a49038ba523ee20dc3598aff0fd21b3c355909896c71c1c5cb88ff085a1a4c346925b02ae13ec5d58b6316e613249038837106220ec387873921961c4c1e886530a6e1bf42158155063a109420f8a95017202fc1b88221031601fc03d830b021a137c3448683096e124c5c048ff971a49bc5c6842d24b62e5c47f8bab0a0e484c3ed92030856132493c8b7308be138c3e787d30f6620ec23e86df06b218648c048ff971a1c1c5cb868d0a0e49e45b992130fb62eac26492030856117c0b484e30f9e1f4c3d9883b08fa1b7c1ac86190c560ff450c86150c12095c47dc33d0df910b692d9263085a23fc3818bad1bee145447d4df7a4b61c0c5d690c724b637dc5c0845d0d762eac26190890abe3eec94386ed20da211419d87b3054e206423f8aff0516040c162528782ee45647b352859ec605d475b5283827a047247fc42d24c6496c5cb88ff17561324824d089218e135247fc50b11f7431c5c0442da4c613e43838b9724c61b6c92d890111fa13ec5b992071062432c0ab8b63085a142c5c084690d8e194c0aa81510dfa44d418e86a9152a0a2c888442d972e13ec5b9920710761c4c41b87e90f662eac26485390a6e063c0c8842b085a0f44329841f11f623fc1ee847d08ba2e041c4838506ce412247fc1691c6923ee47d88ff02ae2d8c18a831715fe2864941847d090a1a0423186cf0da60414101872b0e2d4a0e1ac835d173e4a060e6927f8c6a164293ec07b09bd49ee1999264a4c72e349379262a4f3481c8859172a4df117c3818bab175a1ac428990a2a4c72e5c2839213104a117c5d584c924c6138a92dd26f0a32496a93bc3cb249d49ae11390a6a4b749bc2938bad172e14042918b810d761174260925907a2494c29b842b24d620dc418870f212a496c24a526ba40e1b7c5b9862b09f649aa93ac2990d5149be5c6926f24e90a9e3d987e9103211fc15386d2a4eb1c1c2808b8d242620943ed8b9711f623fc5d5852917021ad490284c50a7249ce29b86d30d9e063c0c89271874a080c8c6d18d087549be3818bad1756140428e8b8108ca49b635890a2a4d7493c50c52698e221b7a933c6230dbd49961138312a4c71f3c3e987b3107611f423f86df0dc60d6430c86230c562e7c50c85890b2216b40e686d705562bfa930c1c304a5497e22f90a2a3fb0f2c8fe525d871e107a92dc1770dd9496635d84c124af494c29c525586a60d9a927c637016a) (ReplayFast.packedGroup 6 0x525610b8086a927104474654918e7e064aa47c0f5023d523610890e0a9170edc2ae84dca69f01349a754898036008c04342bb8032008404342b585760ad4354533fa34a4cfaa43c8170fe2166aa42c3f506cd520e15a81d2857b085c2ef42b782160adc15e86a8812719442d240918122024c30b5481876e050425284d6a8ff161c1b45341876a4d029f1c20527c551f603e8085016e00ac1b3547b869a16541bc40a781120f740535479807a037c0435343876e4d0aa3bc35306d9105620a841b0c2d51d602594738e321df417a547181f246caa37c029017d51b60f8819f037951ae10b820f0b15000e3d0871d00060dda868c0e921a11f9e2be87e70fe151a66fa85311bfd519e04a9134a8c3183ca305465a88a351c6c382af19dd518e0628cdaa8c30964a248256a8bf196c69a545d99ce04cc69b545b855604c4082543f8ae250fc1ae8c2b28b316bc613543f8b7a16c41ae8c24968f15bc2b88b43168e16d45a2543da87a37441ce8deaa38b50fc8e28d56a6070abc98154578cee1762a2ac137025e33f2a29c60f0ae215d4878d0f103d1514606b944f811a02faa26c041007a0962a25c71d0d9a1dec17c54498ade15d49945447828a137a9a8c56f0ae2314c9a88c4aa84315bc2b886cd2841507ea0f8b4ca88b511467982a919d1511615582ad1a95510e6af82ab19d551062aa93589b57369c29a8daaa87f07f40fb8d42a87b0e941d08dc8a877032c0698cb8a8731c6c38b8725267f1cac99f543787ea0db2a1ad425189616d462454338c0a183420f543185724ffaa17cdeb0a6a37d2a16c04b008e333213cc65b04f150aea158d8303e635b2a15c20103ee3562a14ccfd0a6a33e2a13c14b075a137aa12c56f0ae2311c62885bd189d508e67a847b1b7150865a68b47283f16bc5a8541d968a16c45a553ff8ade15d49ff541ba83631dc2de8c7ea83716c42da8c78a83315e4698541781a24702a0ac6970d4612e420584b6a82734e46f185351bdd50462fb84e6a81f15bc2ba821103a550362819198a81715bc2b9836a904f01cc03e80e301d2209aa04c7d70e3109e61308278a80f0f9ca02c3b106d1500e16b8d04a7fb00fc9fe54018762038c1f58458a6b3038c9ac53ff841e074a6f8c845228d37666ec8df1091e34729fec0f7011e44d29fdc15502a200ca9fcc63f0d621baa953c6ab254d4fde287850517854fd65e08509179d4fce38c877d21cd4fc616593e30c6a16229f7c14109520eb426d53ed869e0daa9f5d36d02394fa61e88424a7cf4db409153e5841207a2883c13b220d4f8e0d281cea7c3099c7f1531788ca4c5a9efc1d3059608442d253dd853e08ac85353db8b5648fc2d153d98b2208442c453d78c660d942c853d58c6e096271ace351fb208dc80b53d38c5e114c1b083fca7a319ec1a453cf81b248ba274c46509d14f3635e86eaa7970f1c222925ca6ef4ddc41153c9879613d29e3c6c92599466e264919aa78b208c36950a38d76119485153c3a4921ba29e0c1811ce14efe88584e6a77b1ad426293bb8dbe48b436753b9871e4b949d384bd0b5646cc10593b7805a07929dac5250df94ece1b8842b083d4ec609f8120a75f1fbc41853ad9072200432e53ab80f604729d4c46909654e9e1c786c909651dfe35d877ea36b1c6c8da53a58c6a095a9d1c5bd0d9d43a62b890e8a74321143f486cea73f145c8fe539d819a09dc05191a50ec94e6e9bf86cea7331bac2f88302a72f1dbc3f48819056611dc36953958da21fa440753938d9a11f29c8d3050dd5495692a8367069e12ca9c7c3b506dd4e36146871ea7170ed41b453898b5a09bc32f5387834a07929c2c1cd0c6a094a9c1c7e710194c6698c8844a70316f42bd537f8fce20929bec29d020e0b129bdc10905014de612d8257038608a40194ba5844e2e929bbd0950dd14dd618a86e0a6e70a2c18552a78c6a4a9a966c6dd25994dc684f8c7ea6df43a41c8536d81fa03ec354536b805a4a0a201c4030c020fea00ac01506bd4da608282f50efa1cc29b3c035019e1c329b2c58107d20da22cec59d094e0e429b1c6030c2a0ffa8bfc14701b245fa9b0c2b90215109e3558590884310842134f59809a01247ac476b8c9e1bf213cc7190ed609e29afc08109b94d760748458a6b701ec26e535987de11629abc4fb24ed4d562fd860907fd4d4e26484c114914d462d78c50a2631874898534f87361c6a9a6c6010c2a094a9a5c2fb06914d2609d80f502394d1e09980ef091e04629a2c3c707fd4d0e2ad84588e4312ec390532181ae4c829a0c58706d51c9e07f86a88b0b16140e9406580ca018403381bb0e9a1cc4393933f820a0034051533d8ab6137a99dc74d0e4d4ce63a493378e4a028a99ac3e706cd4cce1a78366a66303f4091532f85ae067c0f1532d8cfe1a1c995c6eb21660c0a994c20d03a544c689886dea5fb453497e52958a0a4a52993c19f037a078c2bb85930bbd45fe021917ea64b1c7403487370f4a046400a8376a37f0e8c29a80d3237d4c8e2c3836ea643023405b531f878e4c7627e924ea63711a425b53198fd21b4298bc6b5098a140c249504da0aa41342998f98a62b179437553138e3e208a21ed1bd0af510de21b806108794c461d18deaa61f1c643eb85cea0473e14813853520454c3691686e2a6171ae48a3913910394c2634d86a7096d))) (q (q (ReplayFast.packedGroup 6 0x41c164532b8bca17ac99554c18776137a8a9c21322a552fe1b4802b016d52e610681cea96f08542f154b18956047aa56c8170ee20b9223bc36708ee0daaa55c3a301aa1c32a53c3b529855296042807f04924be401480b6a57b073c95e81d0a94718042125323876a4c8a2c3c58703a5528609c871aa93f18c433e549d81b648baa49c60b0c2a10a2a43c55d09bd52162fd860b04a51cde0718736a1a308548685479813a026c30b5409880a185a9dbcf4702fa396a9adc29b00654d0632683c70c5e185a99ac62907820f7a8cfc13d233d49d636e9274a64f0a6c14e914ca64b43ac8bfc153029e44d287ec0db012d43e626486d30d0211f2870d12f0cc14366107819ca03301fc9ad426b8c8209aa401c5690c7a200a807c33f16e50fee1fd83ff0c664fb22bfc8390fd615fa806c4690a4a13d27e2c61d26e93b7e11088209c4b1c746bac7c509a11e861b3949b06a2107a39bc3eb016d1c9e1f583668b3b50242e5409381260e42080c1010e4d161604480c3014911de319858a8883091c30b40fd81fa16147be40fd81fa01f4a50922f1d190b6e1d6808681fb03dc07e425b809a46d2128c7ad087103f607c873720263b7ca528f2701fa406439b9013074e096c76f847705b63df41d3844108ee012412887a08883012401b93b707624044069859c84a340541d38037276e00bca4e825107ae0f9c7129011019614d49b3934f0e3a1e6c39287a90f8a029422084d1002216d41bd47a1a02a0e9c0248037276e00bc80783a9293609441f38e252022032c2cec535236911de0248037276e00bc246848f202e403c1d487a108161c6c80887a9098252741eb843885b716747e2900f07523c9c02480fd20321cdc80983a704b63b7c01b93b7005e0b6c80381472912030406c87171d1a46946ba42dba01e0ea41d38037276e03b40178d710d9a11dca4e836b0aee0b6c80883e720290b6e02480cf26ce1c6439987d70232172c2e782d105ae0b6c31e94869f8b3c9c02480fd20321cdc80983a704b63b7c9db802f1f8a4d1c399901502de38949b3901107620f9ca4e4fe38f4a01a27e2c02d03ca3c9c7f191eb05c243626bad49d01120f5c05247a18816106480880c91d191cde2c28f7d0e6e403ca518f7d0832405c0bc949e8e6f16147be873720220edc3d08f270282522406e94a28f4316147be8737202205e4a509493202d1cde12d80fd20323b7c01b93b70b0a3df4069934f0e820e6c02687371e4e00b40bc8177202e402c0a881930a5a1bec295833b090e4b9499281e923d51cde2c28f7d01a6096c0c981410a66405c25281208b3b1674712458582c6405212dcedf024e527a07ecedf0046161407e812f02663df412d901281fb161407e8fc51dbe008c00d873720260eec12d8f7d0f42021c06b94a28f430eec9db80ed005a05040a59007055a0414394872f0ea21d2c0f28fe323d64c9a39bc5851dbe00bc23d900d202a0ed4a4245859c4a161407e8fc51dbe00dc9db80ed004600bc39b9013026611ec8069015076a0d9c1eb83e72022033c1d1871d0e2e1c6c39791a50f52041405282ad0112401c746917f1efa14d421c473781fa3f1476f9015293e049c1dd803701da154c7be80cb0f420414156900702961cda3d0c04907764edc017872f0e3a1cdc3d0900f072a0e5c806933520211cde2a98f7d09be14fca5b45538aa6052426f425b87765312128c47b293a0fd4806419d84a2180c12d40fd9dbe067479380fd1efa04f40179341201a11ec80990150776154c26f459d82de40522c2c02d0b3903f601794b11dbe067479380230036161407e9011077252ac043459d809a012c80794bb1fc503f60ce8f271dbe034c23d901302820eec07e45859dbe01fc03d80c1294e03f676f812f033a3c9c6b98d750b3a03ec76f8037276e00b49f784db201e121c255804d26da03f4386858521f21e6c2c9837c8b3b06747938393297e403ca63900d073e0e748099011028212a4a44844d09ad06760ce900f298e40342ce839f20260e74808840b202e0ebca60814901ce52222cec19d201e531c80683af1dbe049c0248037276e008c016802f0e6e1674870807b01821c6c39294ad29723df4a3c80e701b238948088e8d014e08c40e781d1053a43f2a56c0270046006c0168d731aea52b48f682b505fd438600d90e10f430524a5c8f7c8e6f531c80694a71dbd067676f802f033a1e84809419da97e1cdc76f83bb298e40340ce810d0046006c01680c1010e052c0f291ea833b0d341dd8127009200dc9db802d0e1a1c6c3cd87412992522426f852d033a064c7be54c9821a052c8f581e90b260de2a5fc395298e403239bcedf024e52fc80994c7201a532439b8491202e405429f84d48e6f0d340768736a9930d3407684870e6d531e0179340a97f00bc3d0c47b29611cde08c87370f420dda9dbd4bf200e07bc0fa93b71fc553160a49478a987161c2ef54c182f23df2a5fc0f91e4e0d147be81770676402aa5ec14b05fd52ee2cf81e8a97352dc20c94a2a96f05e480b54b5869a0ddaa59c3b506d552c69a0900ca95f0ebc1c854ad82960eec26d54ab8282529aa54c79b06f6121c09054a788f6404aa52c47b201903f607e802d26da0ad42c254a39d1a52860ba949f81f23c9aa4ec47b06ce4032a4dc34f07520d9aa4cc6c70a522dcaa4bc39706ed) (ReplayFast.packedGroup 6 0x10ac21055ab8a021daaad4c043008216423f6c103036211fc3f6857caa6715bc93a846b2a66054c0e391ecab4f187c32f95a58b5a4b928cac7b30fd21b5c36985ad0d0246542c455a3833a05c4160555188ba5542ad0c3cb07fd567e41b87b308f9567641b87e92a195566aac8838a63b0f2c98e5393a2360d749c952d58ad24b52acdc4c32abb20d4ac6847ca1ab0734213955d21a956668859266aa6f0ffca9b8400a32f0a448cb4e25874e3892acbc6510b4556562a5931cab27117435f519788ba465aac8c42b0ac5563e1d2871aab1b16b41ac8588a847508c6de558ba54e319aac4c4c320cd561e36784752701561602980550b55546e31e951aab0716d441a5581a7ae30aaabfd57b2afb20dc371557b8d6e0a349cb557983be2022abbc63d0b6a1acc2cc53a98d8e4ea2abac64f0d8a551aab9ca7b254e2b22ab8c03b006a0f92586cbe5254e2c32ab7c0370076120aab6c7a90f2a0d7aab5c5b50d661b42ab4c6330b19559e54e92e5154911462a5845107aa0daa35fc5690d7d195e1ae85670782187c3f591330bf2446c32b83de9007200c405556588f63ed2ab1c0b526c6459aab0c4690d5151ae3559281254e073486a921d28d60ed40ce80b121fd53de018836529ed4ab622e92acaabf0d749c0555d86b2040c24148358d6a20d2aadc0830102178aaacc75904814e0e9c093830cb9555e3c184e70be62062aaac45f2a9a5452a7ac5a529ea16aa35fc6bf1031551e940954727ae0894a4d93daaa8b1d8c40082690cbe4a2e0eb928aa7df4fbc21054fb89fa02d40cb9544a23315a435994fa8d0f16b495341af853606ba33fc45f0c82088430f9515223219fc343954caaa7193c36285a4aaa3130c23f554f81ee042aaa6c7cf0faa2064265954b8bea0c2aaa4c3b306cd551e9eb8350832f065c0848ebea2330f0488c55458c6e182c9aa93d5289a07243c055438a422dcaaa0cfbf1cfe060c78841af844a06ba201c6010c2a09621a8c56f0c6a4a041a8953487f7107c20183a907f553f6a7e815caa7f010401e819caa7b057407b8172aa7702cc05680beaa73075c2d243d987b21982a99c4272a66162aa9bc45106d554d694092a72a670ed41b3402f805e0572a98c10102b9435635590d4a5c31adc970552fa9361632a96c6c9238554ae07080b6aa530b04162820d0d56074288cd1192a29549e0e182589e0f059415c819c9ceb39d40c18f06aa4b3c2c0c18e789ce339c478181831f39548673d8f0d03063eea9dbd3b702f205d47504e9b9d365482a91c1c9058154867c98f01030639ba74dce9b1e7a05f472c4ebf89fa02d40b94e499d7e3b4c0c18e48aa3f05f472b551da05605e4797550183be5402a8dc5b50cbd54662d690bd8d5642f2a8ac45f2a29545e2de857caa2b0f0427352318c3616f49c09229a706197a171c45f0ace0d741715001a452047408482c486a30d4430b42e387823d5480084e705c60b7c91855138c82197aa88c17301c247a285ec6330b1242f42c5425184a201a2a87c58b0b1e0ea41a7863306cd543635a84c30da516761d2859caa170514085550980aa0e340195507a232139a3f7c7ef101548de305860f0c2a48daa82c5b5191d40d681e8ee508f640d2a81c45f09cd4f669ec85e10b115406359863d0b6a166491986d0a9ff100c1ff8043227953f60158472a9f7117c40b54f98b1642942c850bd838e42f2a7bc59127b2073a3e6c77f08ca143c3e654f5875e178aa79c2210522077c3bac2e504d21d8c3ba51098c9219f488491c2a4c3089493054f18fd620042be82350cbd53be2d6865e82434ec4090813b058953b60d894eb8c4615f2a74c4f929cf4fec1eac46f07aa13d2a72c3cb016a18dc2004df7878237dc93354e380620d54a6441af838606ba3c0c4550f01537ea6f86a709e9538616081650339537e27a869308de0b0c0e193faa9bb1b8484dd1912135536e858830aa9b318c41138252a6334c649fc476183be1d84a6754d7842e178aa6ac5b123b1443628986ef0dda17c42f7868122194c7e221931ea9a742dc89292d6a73f11a49cf53298c6e4f549948256a72b4e5432f47e78c3616bc3f394cea9a30c6410d8271216e47968f2875b8eb620f2924d2490dd5533e2d791d8a99b0bbc35b86d0a5fb15c497e51ef8dba47ba84cc6dd213146a62b491a8813b184404e54c78c3a531a15bc143056d000e0268002a8a717f4a29536982624da28dfc137237d4abe36192aea3e301548f853f78d624f0a9fad3f727e94cb62f6932ca5ef1b0c97b475d8c821d72a64c64f29914f3631f93cca33f01448cf50d984264362a3dc3a128f5029e06480a6a60707c498142938a020a4aa5dc50d0bb5489e3599226a9630504a5854a78422529a2c3c2110b0d4d961dc9364a9170524a455483841e520aa47c13b291d52062a29480a8ff0ed4a3f5461841652ea9e9c3c927a5209e2fe8826a703186c9c053878bfa51829b0c14326c14be610692f8a54b187495252d18c3a4b4240fc6b9103d207635c881c840b08149c353ed87524fb2a65c3b328151dae362876aa5031aac94050fb808243eaa64c6c527b50276080809d02b93a6e0ba81791d35531e89093cca6b70a749ad54c5829e44f2465c0b50ade0f2c200861702a205541b288caa987132c41e86e2a7af1aac0e687fd27ae08a41128033053a)) (q (ReplayFast.packedGroup 6 0x2af28bcd5c722f22e6c38386b12b8a1ac4aeb914b15f20c5499551798e022e5c30e86df107220dc25d87e922f22e54359932cab8f0a441478af90d06571c5cd87072bae57165ca86492b8a1b7c41890950dd6191c54755c58db6186431486230c5657145b655d7a296575c3148b6cabaf23bc4769147108e210c3f587112c2e284c05a93d710362e4c0d885b129d5571e148868328231c045cb861d0dbe20e441b84bb0fd24cb45ca91798ed6193c362852522f22dea996c5b50c7a20d42cb86cf16f60dc425f852527514b7626a85691b76130c61f5119a8220c2a4cad2dd0d6e26543839655265a117cb2b95d717c6577428091192c8a2f74ae38dbeacaf1c1c35b965708be433c18a8b4124be4464b2285010a1e2cec6df95c71649595e38386b708be4e6cb2b82832a7e596c2b385e70bda36fc36f84ff106202d484a881b0dd6073463e565bac8a20644d3883724ce481c63e93d71835595e22f8a5f24be4464b2285010a1e29646df8a412b8f4f2c27f532dacaa1adc5e78c6127362934ae38b2f05de0c549968d9b2af5571eae386df106242543758647158d571e4b6896f0c52188cae38c06acab0a4414695d7179e2f8caee8b0b0a0259548a586df17ba4f2cae08bb4acab243c48886290c4618ac5da8bdb27ae28924cad2dd0d6e1c041df96572b56265422f90cf062a2cf430e86df106e20c496a91632caa2ceaad5c45f17be187436f88371062206496a91630be62f74ad584e0932b1adc22f939b2cb6187436f88371062206496a91630ace36fcb2a84ff18ee29644ca899727ad596e22f8a5b2cb620dc41892d522c6595463f565b9332266c933920718f24f5c60b5659898636eab2bc3bf0d6e2f3c62e861d2cae2cbc177831526ea579e6cd95e6acaf317430e86df106e595c40c845d293230c2ac3c5bd2b0d595e6df965709fd4e6e10e83172c2e464418153818b7a4e6c9c0565792da25bc2b38d9b18b20c5c9eb8a4c877f0a445ef861d0dbe20dc3f483bf2a1a52645e143bf85222f7c30e86df107212ec16782d12aee2f743629499077d4b765c38b5d08be584496e8b9aac23117c3808b970c3a1b7c41b88310f661fa48b19655172a4b54ab5828f2c21595622f876b2ca71404271561188be0a5ca4c8b7b098620d4b08847eaca311742618dbb1031593e364964d871e4e9cb25d471097959262f8830aac8f077cabb5645902e2064421883726294c4e85b93131061553619082912a99590e2da8596ac831ac440347ed88ba1fb2acdc45d2b3556363f487b3090a5634367555d8e3e1ebc411955cac7f0cc437550c58c8e144c862563d987a560c63b563b90321f3c27052318b7a159c3588847108a1fac3f49587103120f61ae827124610c1e183878709961f4c41e86e10bd2540ab1cc45f25b958de0b190baac6b13ec85d4017802e1d0ab19c60b04ad4f2627d93c8a62b4c5436f563186ca0d5a925d2e524964e9ab17c20326d158b63188256ac57182c8b35615a4d6311452f862b0dbe585441856298c86166aaeed5dd17c5475e18b821d0c56475ab13c3272bb545e62808492877f20dc4189163077e193c3b585010926424461843bf906e1c3c41c84bb077e58248bc464b8c96232a926c3cb2019124e35a84c308ba1c3c3f48493249a20d2b12cb252b3a2af2b11cbdd2c4316d4898561f967a2b5c19294c2ac3b16d4ab584d90cbd586e293876aac3313eca725617862e485ab0ac51122c64242a61c3152985584ea8682ab1b5158462e39368ac1f31049028c16ac1b0a3c94e9374ac17442c84856098a022dcab03d593106d4aae8658308a2f34aacabb9179187d4aae63f8c410d664aaab02c173011e0572b01cbcf158e2cbcacec32523cd4b46103828887874b4436f43bf98ba55dc62d429587860efc14a5393906e1ecc41c87eb16f656745c9845d2725580642291648f632fec6098c1709861ec2affc0dd245d189631292ceabfb1b1c35455fb843a5372afcc9a7134a00caacecb7b2b3a481aafbc4df096d57d6020803f059157ce2938b72a76b1b1c9da52cf85da0d743cc87b3259e446c0d886cd0582040c24255f1871e1b2432893da9d1f3dfc79481751d1d57be1b88428abdb1a6c37e55eb9076481aaf4cb2f170e481caf3d57b106d43168629172a1ab18d486a47458ba24b9214ac297052a02643a281baa5bb144c96e84e2abcb145461855e383be166aaf0c64d088a19f2aefc50f24bd57769fa95d6abb7191c37555d9a12a4fe29ccc63f0c3a4922996c78327311a2e996868b1032132c9ccc845273144668a3911910854cb62fa932ca987530c85555d7979e4b6c5f155d58d62574e289925eaba306bc0d28402ab9f0ecc26f55cda8f20572ae5c3cb09f64032ae4d397106d571e9eb8c58967322f44658b38ab8b13ec50988ef11da232c5c9517989861ad48bc55c382ce0b02ae0c83122c65452adfceab1e9e05d47d355338d561b1ca9955bd888a56ee1e383fcab7311141e3924eab6f089c99287fd03865312adac3b106dd56ce04f819cab3f2ed45ed95b306ba567aad9d26717b5456e22f913f0e22456c27342df85be2062ad8d50927b556be25d9576a71b100c20053138d6e4e32415c64f0b451fb635a931310691ec62de861b0f621b5c17682c30fda0b123d8c82b104a1fac3d8857d08fe06c408182c8ab5b) (q (ReplayFast.packedGroup 6 0x20f6afa896f149a317456390bd04e219043d8c5ad22610b8e08a81572a5230540a793dd2b3e059c0b28109023a56ac08a87452a520c4c3058299107a117c8ad95890fe20b8ca8487b085c7045414c95f5062608b4307860b27ba1d1436395b124ea4b340f6947705c6264a41ecc5d107a2b1aad5c11527ba54a4acf81030626185430786030e8a4d8c20083b106b20dac1a992750d8e56aaad7c21321fd56ae4ca83c30f6a120aacfc8ff21860bec0e85589ab3e140428886fd0d8e2af260ac7010e890b7e1958dbf1e9e0b7c7fe42e385c6535460a555d98620cacac45529822a0c4c30587450d1a1aac38086fd0a0254a4acf483d8c82293462c883d180d54a6aae95290c82293462c82710b7a44c2acfd529158d557662e9529ac160f0aa6cc07b0511524ea4d964b24a9470e1a1952898fb0a0c8b447458e8a536422f86b7022a4f74a498b4105de0a3494e8c7d2aba306c90388370fd24b54a868c83188a1c1c36491c2aabb53643a2811529262d049ee87070d6e117c146929d18fa18cc1778adb134a054c0a7915b2bf21dc4412832b06ca5434a6682e5188a16b40ef858919061a3432495b0a53b159c94e9266a9274f7422f86dd24ca0a641898a5f2c2a180c305860f0c2a08b40a790932bf220c48b184e30a020e2420f949301ba025aa97cc1b2a13570490354d98e8a525e35b95d2a7cf0e241ab51d3932e077c44551c38ba2192431693db23860814a97497d90ca296495c90bc907f0bbcabd47458e8a13549ef8c611862130c6188ac722b20cb44be4745822a1c1c41f93df0e8a31828d7d207106242545638c5b865a576a3a2c74518b646bc5979265158e293419691d2a35f316c35b82ef051a2b1c19681df228e46bc17253df82ae045258cd207163120fe08a870727ce045414c815718b22cbc41f856705de18bc3188c07149a0c64af4483f822a0a6462c8b2f05de20fc3118c5b1b76489a41fcc590ace045414c8b2f0d364f7432493df107e301caf48319149a504614194d8907f1a6c324958505421a9436e815712da20fc30b93db045a54229f3d3dd0d6e429c305822d02ae053c630896d18b22b1c19786470dd6211c25d94d518b61b24ad852dd89865572961c5892936491a95dd64718b549a623492c2a46348c49fc51a783be1e0c7fdd1ad05c9265622f845d18610efe3cd9496859b145497b4115822a0b344ca83bf1ff658445c34ffb822a0c841664df1906e20c440c9163257526564ca83bf06422dec35a941095ab072c95e4995877e4ed4380863b0c9e26545cb8a8f172a18742da86df226220e412f95ae932b0c7c56b8ad50c3a1b7c41c883709761fa44ca43bf86420ca45cd42cd9be21c0408a8df1059a2f3c5ae86b7077e56aa166c6d916ba1adc8d384d517861174261870117be3fec2b8876b0d8a140408b92af0f721edc411950d106a0bbc16685bd1616205c5ed8d150d564f9a8d3d3b50e022a843278bdf17ba45e630e85b50dbe4ebc8ec4df196ba04541978be2932b55ac169957689971fec8d391d8822b132c6f881150e022f7c30e89951ff718745e18bdd0b6a36f641a8dbba4d220924cacbc30ed6193c3628501092610de41b86de822b37c426a84cb1786130c6de8dbb08ba2d7435b89950db61c1c5f183d10c9a10dc51286310c2e2a8411286470dd621143f4965125c2543408a82cf1ff510de2658b5d1be213545e18be3098636ec22e862b262645e408ac4cb16ba37c426a8bc317c61c1c261899516164b7421b80ed022a048c7a652dd88ba2ed4903959f106e18b42e886ab0f66162493bc359241d10de1e8865509862d7435b83d70c5e13ec22283f920c20d6421b87a90e5a49dc42286eb0c8e2a8293bc4c308ba1ecc3f484812a1a0bcc0824df1899626546f894990e0e2f8c35f8bdd228e210c3889207176a13ecadc4df1899626545128df117c649dc35f8994a4ef18ac8bcd14b17b937c638093b517be2a8431d864f04e2588a3f6c63f298d1a1e06391c0899726543f6870722f21adcae3939b099637c426a92770d0e481c41b8831212a594462286eb0c8e2af2343c4d50d0e4b7427d8bfb08ba130c6dd9644a5bb135483395b909862fea93bc4d514825964ae24df18fda1c1cae3917909961afe23485232c9d1a1e60d84fb134e306c141953f0c62192436d80b529ca49dc465881b27da19d410285a689971adc34392dd0996320c6f88c3e89971adc9cd868725ba571426584fb0d7e18a4903914b106e564c62244cb8d6e4e6c34392dd2b8a135483384cb098618a48a58c44ab8b297c5208df188ba5912343c6b70d0e320c85d84fb182a481c425c831212a432cb2486ea8d0f4e6cae286b7217613ec35f8629240e452c41c87eb0976487c63e8adb298647643438b408d7f306c8a3914b108e4cac31184bb062a304c58c92a70b5a476455844cb8996306c5fd914708ba1afa265c28322ce132c114822508b611c423792d51be257e235fc6bf1089132ea9f86310db649dc9e491670cce140410c830b0f0a132c25d884b0f96269c6418adb1196535463e55c594be29648a3884321624cb63fd89e88fdb45e4ae387012c361adca4c92dd2b8a13ec3f68c15187e481c22e929c8fdb575c30e85b50dbe1fb499655d7982e3104b039206ab8b135483384c3188230fc30e85b50dbe4cb641c84bb23b2) (ReplayFast.packedGroup 6 0x2dec2618c17142630c45b68c772726481a618c3cb09f6537a60bc31704e2404a609c2e3022a0c741998b5d151e1c04216861d23ce2be411086f50df61b642348b9b16da481c41c88310fd6432caaf8b930ade1aac9b986a8973711a49e44b3b85c62e6c59d95d5170d2cee0ab8b3a980f0bbc9744a4d8fd2159c5264bcfa93653225e1d32b249117c622f874488c320c42f890cb08c12e5e2da81df0eb92c6613794ed04a52b5eb2593a895a7040c1604a5f8442264a526d587103128d62b8926893d31b2496142e393d20b8c08a83330d6e28d456d8a4d190e187432086df107220dc25d88010e1e1fa4b238a5b1906311436492e5071e19442d685ab299a1b4432f820516820bb4137827129c2297a526c9e9022a0b8c51a8a4c94b71adc26185112519293619989a5134e0c3c0a9814f226a54bc36e9340946b525c4f4c11505c60ccc4f4831d146a31843f68c5c946b055c17149e985c6045419986b713d2055c60391af18c127a663e815718c22b1c52690b918b52666148954d2aae446207dc0fb0245264e38a830292db0c5cafd42e385c6117c51a89930522045435b831d12da26644f4861d0dbe20dc41888192196552a4f4d555182d266694e8999063a0cf405a9167033a08640e6961f0c3a4ad4185496d85224e6c52d896d13d1266663c8ad312db187495a92d285c728d44c98291022a2cec17186b7063a31749cd861d149a580c4b686df1332304c41b8c3125021ecc261927693332b5c62e496d822a0c749cd8a4d12de25b44cc4ad78d8e187408a8ac712de25b436c86b70df22f6c36f8c591072551c25d92ba93334f5c5ed8c5893272cec1718a3517be04545508bcf0c3a1b7c41c883709761fa4b238bdd0ca61b144c98bc30a22124a4c9c6c50ca614a4972838f06764ee42d685ab0d261a9ca66820505862c2a487d2130f711e9e0e695a28e8b59142f385ed22450b3616685150e1e5802171ca350db61adc3a28b3b121e0a444c98ad7133218746098c772c4a130c22e82910d6e045418e8c15022e2c6441c8837097646b438787e905c61e9c24b8b97106931de95381cd2a6a4a041da8031069e5324912909d29c1304e35b8bdb022a0c746098c3d240e11742618117106e46b438787e90f4e125c41a963d172f075c1b885ad0d8a16a24ccc9991336310422e95d72c3e4a7463f957518f12b5e363852515ae18745cb8be3182a2c6441c84bb0d7e0b8a60ac2ef062a4dd4a6e88370bea55ea5f1c469254e4a041da9492972f2e5c5f18c13240e20e425d96470d7e31da5f1c2910d6e2f6e30e86df253a20e441b87eb0fd2561a5cbcab115a62ce690391bd2abd2b5e56b8c1714fb481c512c83121961fea4c9ca250c3a0f2c27d900d09aa53941ac80430c6e045436d86b714fa589426181172702264c13791670432182ca6e8315167129f61e584fb201a1354a7283590086493c21580b5022a1adc5cb845d0986045c9c0899304de29f40ce81cd15a52e5e4a88abd27ae190461e85bd270528961e584fb201a135435b8ad7172e3102487c11516761d1451a86db0d6e0c74488890f15422f7c5128bb5240e20e441b87eb097646b43f4955f2c8e2f6c5ee864f0d8a551c58582ef051a533494582e4944b243c48886db0d6e04541e584fb29ca18dc806835909aa2f0c26181172702264c5ed826f119758ac4654745822a0c7435b874509aa2894148939b13d229045cbc45d0986045c53ec29122b21fec68a90cc944b045451a84d5144a2f0c5508bdf0986045c1388992932b193c362953893270cf48ac8f2c8e8b045418e8a3508d2265429293c90e8a481c41890cb13264a1c9964993a40e20e440084bb022a0c745128aa117be09c432096472b4e264a4cac115063a28d44ca9635254a29f22c3c2250b0d2e5618a9196967b14549634b3b866a045253ed14b0d7e264a52cc6ab25b928d608a8701066926565f182df14bd264e5ee82df14b11d165da8a3505bf0a449cd411585be264c57c93df170e117c3a28115293213545bd84c30d6a265441b87b30fd20a9cb099550932b424c90386df14262db430e8c7d0859264e16f93df170e1d1408a92651426424c41b88310fd2458c84885010e021daca4c8b97172a560c5bd474585be2e6c35893df2ba62e1a171cb3b167a591c53e42df8e8a045416f926b0d362dcc08a874505be49ac352870127be140414586b72932194c4ca914309fe0b8cb078df112fb187436f483d8a021bf2171c4d52aba2b1a16fcc1505be1d14171845f22b61fc441e897d0c3a1b7c41b883122c64244a8185010be61dac9709647167525f659e8a5b26260c641958d9a907b117c53e89e9216e4c4c418875f8be6458ca8142e3a7be0b7c5978a4d158e0bbc85b83190656579a16fc1150e8a0a6418981570c0654a4afa8c1505c60b7c3af92a50dbe20c48b190912a2a24d4a99851117f51d7e08a874502ae13fc4b78ac72a661354aae42df85c604540ab9529182a0a64afa814f062608b430a86030e8a4f7435b883d08be264c8ad875f0fe220948e9915905be059c47f82ed2a1a1b444a8951885bf045414c87450d6e562486f81ed12fa424c16f8836ab1311cc012836529c642f41fc83b927b1474e14c95f5062608b430593dd0d8e56c4966897d23a6266c19588089327222c8ad90bd104a16b441a94991579))))) (q (q (q (ReplayFast.packedGroup 6 0x4f5c59649ed90421adc148929d13da20dc4188819219617d4148832106152a063d987e92b3529fe41083870cca1adc148929d26f64c5441b87e91032179c9c18c3b18d2130c41a930d0b5a2cdc953896d14a927be3558b3693db1b7c37190930c3a0c54989466588be117461d43878cca1c041c349bba712499a1c3c3870d7e4e9417184c9261a19941c386b7052226ec30e8bdb0dbe20dc3f491cd0b6a149423493c90642187436f883121961494363829127361fec4f68a7f17c62b724ddd3a505c60c84148939b070e199429284692792132498689bb163a2d2c54088c9118e2814903938510622d1486586350ca643ca4ddc29127360e1c332852508d24f240aa86c70db61adc4dd89ef156a15bc63b86ab10de21ac35489e9221b0e249ad4ab594fa307a4f7c6b70c46499c9c288370f9230924ddcae5156a27bc90f8c7715bd0d8e88683628ccb4f4c38282e3099226ec332923b10420a449868a0906424e6a91dc4c924764f4c316838705220a0ca9f88cb26fe481c41883212925232ea9f86db09f6232a91dc821261a2362332d3d313761c14171866506c64fac9e9862d0d5613241c386db10421adc1488a3d0642481c41b88312b1a4654865810305da193491d90ba86c754d401283628ccb4f4c38282e3070e1b6c1e5815502a244349f5862d0d5656a42b788210d6e0a4443a8321217a16b433291cd0c2e209410c94daa21b0a0c0e6938086c718b435595a9050654d494092a7039a0d8c2eb910d29c126ee9e9870505c613241c38821052226ec9868b4911b223543119267064225b44189493141126ee17193d3070e208435b82912752481c314883710621f2486589bb136e4a1c19092f725854ea69e9838710420a449d48c231296251c3119267064225b44188a3d2927432c97b53eb843a0c5c84dd09b2c2d4f7e2e8858ca6ff20849868b20a587299c31192c324cd487e2d8921f26fe47329c4c5b12711145e28b846907a242ec9d3854f24b949f603f927ca7a74e9438353a9ac6a0e1a9d2c8ed070d4d360e2934ca7271f6c29b532ba322473a825c63d0cb90e1e1c3870126e61adc148904b05c61324986932b0c3a2f6c36f883710621fa486591cd0b5a1fecab9896d13cd4cae82582e309924c349b986b705222ccc566831f273629449c98c6524ce4e1441b8c6b0fd24caa9c9c97f13064f5c9538c0d0b5a481c9c4d22d23994e1693393af29a920be41786010b2148ce91991cca70302d40ce504b8e060e1a4f4c6d90d8e1aa425e910302824faa2c5c70302290e1e9c282e3099220849c09373131e262c35b8291261a2cdc2c5862f06424e6c52a8283016a4f5c8b3881b070e182c30a81c903320654043845327a619f4a5983fc8b17304427f8629240e20dc3f487c9239a31a42d6862d0d564a9c4f4858b0b12295463790d729360c5c825530d8d6e0bbc18a930d0da50e1e9c282e3099220849c09373131e262c35b829118d2499c41b87e9239a1b4c2d685b105da0bbc6378b370c921b24a9685a3070e4e2452a90fb27360b0418e810922260d229c4c0b5040a206a9c2c70527014e0e35b8998a703208435b937318e618749c082e30dbe20dc3f4938323994e0641093732702159c6348c730c3a263c4c586b70dbe20dc41887e921964e146dfc30106420cd46df538190424dcc639861d131e262c35b829117b61b7c634883710621fa48659381270b4a1c60a8a5522462cda9c0c2910d6e20849b98c730c3a1b7c41b88190fd220e4400913303364dec60893850a3a4e029c2c8210d6e1b3c9c1c5ad0b6a4b94637538188b612fc23a856308560f7c2f78c17274e16d4637537b90424dcc639861d0dbe20c486586b705222f6c634898f13164a1c60a8a5527ae2cda9b9c6b7265b117c4ccc32113314caead291cca6274c4c64951cf8522473a98ac6df240e1874616531393ae27545a993d714e145ae28e916aa5ef18c432690f387a205540a8830b226a0864879523b858a1a94277923a97871b245e152e982ca100a1b4c34f06d14b4e3268422a59310c430f866090970f1c200482186461adc148882110954b0e3e48836a5831b9c383484b90961b7a95dc5ad23994ad69298536a51b20944118711212a4c5293bc42b0a6d443617e910c8f931fa43e448218bd6179441052698c9a4b228e9c50d258d46be95393892709465e08b89faa2474a9c0e692810b5a0ed436882ed05824dec3d347c989924b3c369474f8f921d3a88cc4310a6d443604382ff016207340ce50cd898a14da859d1f5216644325e1c38f09791186148832326561b842308bc2a173105c30b500d80fa01ec17f4f2d82be548c0434edf857205ca68ac65f0cba52ac3674c7f81ee542a390c5690e42476263cd31f18113176388920698b7191c76f4c598a3a4b02166c32f0599136630e86df106e1fa436884d92261305e367865d097e56421e6c0ad079a0ffa33fc633227a19fc01945a98b520dc424b4c13a5ee31325c3c22727492d7631e961c967716d440e4a8f86562aaa476c4f9217519fe1b283f8822b0b8c47788ed022a0c7419e8b3b06661c045478b5d085a088430e91e715f2304c5c383070dbe19fc18b883916da284c3f580b527ae06745c981b12a2d304e1718115063a2cec547833316ba1c04216861d23ce2be437d833d067623bc4768c1309aa) (ReplayFast.packedGroup 6 0x29fc1698a9092371ac492f91871592210c388920712362aca5dcc6ab17722b7457186ab0d66469c56484c90d561a4c91a884310921c44389920721262acc4f593c926ae140493b52358a1a461a88cd1250dc5412633e8601083d2fc63178631146d207e3599235103d2fbe41890950a1a201a5dcc6ab17722b725f6c4a509a92ee62648bdd0d562ee25eec6b30c3a16d49dd4bd38e022f1e5f381c7173d2ee63808ade97371874abb93af0dbd2d8606c80be954b4fb42114a298d26246e28c91fc92332e8c0e38bea8a7b066c1a4410d8a7a2d845ee810d17e214345f7873989921ac492b453d821a2fc45b08bdd154a2ee448d8919031e064429e842b0e7219543178bef0d62469c5e983cb09f64d5c1fc8a2906b2424c41b87b30fd243e493891cc8e732d8408687068a7b2d845ee810d17e214345f7818989921ac495a410d96c22f745528bb90e022fb45f7861d09921b7c418883b22c61c4c08681890a6e1404283850b17a62e6c5e3418997ba2fbc2648533031242445e9418989f6149c824410d96c22f7430e86df10761c4c418873917de13245528bb9258614f429c8bc70856140428386c717a60f44329949908d2446420f831d017248bc1c2818900f60434afb52cf8ca6107a5b0d2dd178e4b3c5f782cd16c1114627b931d2c324f5c22852dd954a2ee49cf8bd3259e144c96d8bee954b481c4189163154a2f4c8b985130a0e2fc43818bdc954b2a944768bc7154a481c4189095259e145435d88070e0a2fb2419c63f10654b3e3818bf0961b0eb41c84aa597ba481c4189095106e1fa441c88010fd618a45528bf10a1a176c5b04aa58e022a945f68bef16c2190421884c92abe1adc330865d0da609c42d682ef16194b0e28592f4a55f0cbc96352878506459a8ffc2832c59447e3148681223e47fa91ed4792a6144de3f091370dde1f4c2f2923ca48f02540ae425181aa094291dc3b92929487e29b83712b59476e28486bb100d469e282925ea32b1414891c7e10ddd446621591da961b2c3451450f38a56107a859c6510d1a1a3c2d290e92147081c6f6c1ab03c937769728b589b7f18746de4cdd88be11f263bc3c7088a0fe260ac38b0d952f8e288920497b716b45b1d4eb237a499a5a2c3c10bf12ca619490b295ab18cca7b4ab58a0a428a51ac6db146929fe35c962894b318bcade49ef8352520a4f6c03928e90e1e17d8386933316b42d885a3193125b603e85e2925b16c4649482b8522469c8e74665833618dc75f80f72b99146e362882a870f084416042f18a364f22171c33b0585071e33282f108ba071c1c382e30e022ca430e86df1062432c3fd8a788ccb0bc434282ef062a55fa171c1c70e060b8c380866512d91f2638991188ccb0bc422e81c7070e1adc3e486ab0cca481c41b88310fd2432c8e685ad254e4a1c52385b5148a193c36285a5248e0814a8746658f92199427d82f108ba0e1c35b8c01125e24b430e86df106e20c43f490cb22464a1c51847c98cca13ec178845d070e1adc1488999240e18a441b88310f92432c3fd8abe933330045ed8bfc92db071c380870305c61994178845b12cf149c5b1466585e2117422f83870d6e0a4461b861d17b61b7c61988370fd247342d692a712da28fa2f9c1ab03d9125e1c593da85e31adc17884970bce1b7c41b870f05224a743d9847f08fa17cc0e3870317c60b8a2f9c6b70bce1b7c41b87e90d9e16b43698359020620ec389883122c617cc2b4930d038e0e1c381870105c613546f6866516522c9c362882b12ce10c46ee85370a7a103c0be8cdc92cf2c5427d9503164519962d682ed0ad20b046d483170cca1aac9538589058a29142fd84d98d361362332c5ad0ad2311c32786c509b308142d2449785e24c3435b8291038e0e1c40b87b90e060b8c5f18819106e1b7c30e9093240e4a743808c4912ba256c6008a4727ae2ca21b1c5b50b622d12178c1c70992162a0e3c821070e071c22e866509b21adc1488a7f261a2cb41788c05240e18a441b88310fd2432c36992cf189a0d8c525821d062e0c22178c29109f60c849cd95b91495071e4b384d90caa0e1c41086b705224a744cc930d038e27b42b485e70ad61b7c41b87b30e1e1fa423f847d0da61b3c1d082f10b921f5c17987a30e6204140778379092d27b635b8821070e13644b38291253a266498681c7103220dc90386df18464dfc30c8a58838f30146268b2d240e18b43558837232a56343d987e905da040c23e86cf05820d642d681c7039a2b524ccc6b70522259c1c388210992130c08a8c05240e20dc40c8ab5133230ea4b3c4d90c5e0e1c35b829114fe259c4f6852d09aa31dc4f784fb182927be98688211b7e179c2f986df106e20c43d987e922c6566c8c489ee9b7f208435b829125ba1aac9c18b3698ef136453f896713da36fc27d8c769b7f208435b8291253a4dcc6344c77870e14b426a86b7052230566f688170f722f8e28592ae92cf20841c384d914fe0a4435b896712d64a749868c4d165a4f5c9f58a4a94ff13244f6c705022913663838a7f070e208435b82910602066c4f69315106e2f8c22e8c550c3a2f6c4b68c15189a292c59692a7158a0cd42d6864109b12f8e35b8291156a206258ec04d0092125a55ac4f91b7d27b61c388210d6e0a444f6845d18aa259c4b5861d17b625b460a8c4d1496)) (q (ReplayFast.packedGroup 6 0x424c8ad88311086458c8a89091107a32523bdc333192a1af4ae946498d7a118215fd163219620a200ac4fb016a4d5cb0c83b1002a05cc15f81090b770a040ce4015832a06647964003802a1ac42dd8115000618745f786de80071dec00a86b10b7604548d384c90d56000c903909315922acc4f593570a1a10ac95a40038ef6005435885bb022a469c35580031591172610184c90a6e0e949614003802a1ac42dd8115099220dc3f486d3239a080c3d9938310761c4c00186ab0ef62b7c32485930d1a143439c8537092604d406983a50b921ffc03486bf12a51dee00a86b10b7604548d384c900061aac34686470ef64a3437591cd108e210c42485ad0ec61c4438992070dbe424c2f586190c3a143429b842b2212307c531935718c91dee19880148b77005435885bb106242543bd87af8c8e58fa3bdc5bb1062425400a86b10d561ebc3bd8aa302ae574c56447afa7f21c1456f477b86520052343c693249516ee3498abf0d0e005435880030d561dec2dd8bd12c2e293a3bdc015240e1ac4ae986ab18f11a1e00a92070d621aac34381572ba625cc4bb8c0905e718dc17946878d56005435880030b76424c0ab8a4e8b77481c92f850f0dbe424c1e1850114724f2c51b430b863a0c4a00ac30b002a162a228c3af0422178a00ac30b0d5600542dd84510a4e4b72228c5bb002a1324296830b00061aac2288b5f17a21afc26a8bc50a16045c8ac8f6288a3193c34681c717121afc5be850b092620dc22845bb86160054355931308a31b7c30e8bd2887702d452c4015861610ec41886df0c3a49dc21d88310fb21ebc18084c900060c2c151845f08fe114428085390a6e04bc00a443b88761404185800308a30ccc3b5443ba2c6000c185864f0d561a34199870124ca0f0c8488837092657cca4c8c3286171aac48c830b022a2e8c35b8003087620dc38787e9239a16b49b9850725ca304a21dd2070dbe424c611861d14ce31f4649430b8d562e8c0018693061620dc387843b18b231346098a5b0a0247f4634443b8d562464611950926e50efe10281c929e90c2e36f861d0e0a324a14bc4c9106e20c43d987e921960c2c3448683052e11fc8e6962f0da50bcea7d95b68007425c48d86ab0d2610ec1df8003191e26ac4d48be50d62191c19386eb108621243888713240e585c60e8a6127924d5c22885010856480c08a40038876425c48d86ab00061954382811509920bcc48c86450d6658fc26486b30546211c422884909761ecc3f48713239a1b4c2dd85b90d0e4e0c9bf4687809a012c53f43c58a024f22179c6450d66071c0ef89191226245c40f832d22a24a342dd85b92296211c36985eb0c561d8c17940038876425c48d86ab0006077c48c8bc72aee44e48a84003a12e1c1c1df843b12361aac1e289190d56000c1938b5e878b425c48d86450d6610ec355882510461c4484a89190dd60c9c36f861d17cd000e32286b30d560a8c37588430e22481c0018be71362307c4d6961708a2298a001c6450d661bac4238801097618742da95772ad61b3c985865f106a076c26684cf04ea439c001877a877f10ec84b891b0d561a4434783bf17a2318c63489770d66191419386eb10861c4490396171812293c1e286650e0d0f1635583bf1236318c32286b308762f4484b8c69064e1bac4248713108a1fa4343897512e20a8c38281150992473436985bb0b724dfa1dfc6ab1236425c21d868725ea0efc8a38705244604521dfc6450d6615a422f861d0b6a2e6c5ee86df226236fc02581db099e20e441b825d097620042fc87b30fd2165c32e83c52ade0efc68a51479926451c5f34687838e043497d81df022a2e6c3828be68877246c355843b26f61ac4323815718c625c44ba8b89065a45440ef8847108a210c3b184bb0fd21c44b2391d918ca16ec2dc8705022a132436f90930da617ac179c2f304da1a1c134538982be0d229c1c037007612129bfc50d25854dee84b86ab08764dce0ab8c6888770c0484b891b0d560a8caea8c8f0876324c5cd81df174510ee32a8705022a1324283919b24f2484c0c781910fb6480c21d8014a63b097c89853158dbe4c4e283960aa61b0e2425e5147864e451a97acc8f17ca1ac4323832725ea1baa911c2a30d66469c4dc89b50a0e488a97dcbeb17a21ac48d352f78d262afa332d4fb0cc9451e8a392f5a2b6210a84bd0970b154b765c481c717a1488e35984c92446484c3ed8825239a16ec2dc92c38a7214dc09a80d328e5425e355909725860c045e952c3a12e071c26486ab24af2f745ce50978992425c92b8bdd245a043292bc4c90d564574916c6ab0d1a0ccc189870124ca182c1e186fd1076140497d509789921aac84b922d24ae2f7493b852717a149de355870102ae319292bc10d02ae318a916c68d245a2f748fd810ca45b1aac346915d23f70ccc189860b0df945763808be6a12f141c26482a324261f6c901818f2c16005693c845f0dc6424c8ae831b0f9e1e343d9872d0f2a11fc23e8105073a005221dc45f106e20c43d9916308fa425c1ce843b078a55b25dcd22d240d246e3558bb9022a246c3818ae2957f14648fd491b8d561a4c5dc811515ba246c55f851315912afe3559257098623b455f52578d26246c28091fd1566481c41b87e9107212ec314914b0d622f743698adf08960f44326841f06e2) (ReplayFast.packedGroup 6 0x26c61948317249125de26187b492eb10dc2898974834306846354975802a1ac40018975151a16fc3d749758006188c21b85010d261a3428a832f12ea2aecb26914b159525d600185bf22a11ed61ae92070f6a483a4b9d1bd240d25c619687ec92a742548a8491b8b8a07eca75491786b24c1a489d16324a122262648114886f000c21b85bf230d10de00a86b10006188c9638003086e20dc9334437800616fc3f480150d6210dc08a868d0dd218ec323888909260cbc3438a8a91130cbc549483d8712107a343c51d0d0d207e09a819322f60bd232bc51d0965172626684cf03fe03549f944378cae10dc00a84c90d62000c151862324ce469c9639253106e0cc43d987e902ae4e0c8e686d31112172240ad06d02f63aea32bc6570bb510de00184370b7e176a3b0d2e5021910de00184370b7f210c21dc71124cd10de00a86b1230e1ba437685e50c760ca400a868d086e04343f48493239a16b46ee4307865242b2119c50d25ad00560018623002a1b7c41890950466005428685be84674b5c2ed8a96802b0c1c41c87eb002a08cc3b08a730006188c3268815088a0a0ca4f85ad0af60d6421d4815802a1934183883922661fac119876114e6000c3118c2f06ba4bcc88d81b10b5a0a0ca4f881b0856027c1f247618006188c3b086de8fa305a41fc47619062458c11985bf0fa21d8463a47d182ae08cc001862317ee0c5c10e94dd175d16fe3e882330b7e3222230c31708c11f4632b85bf0fa11fd680a8e9f04c23fda3e8cad922a22e623bfca9706462aa2332c09f1035195e4218711060d16fe38280148a2f141c2888c4284671c0400a41a1888a0f1c32691dd083e54ec9f68a5882b70d6490841598d221a3c9a04015834208cc00a85bf002a06841198c710c7e531c5c74015802a140434993c9002a08cc28680150466000c97b8c851832481c41c87eb223616bc64085150d7e310a00ac00324ce08cc00a863f1062425437486bd0d762e0c11980150c7e20c484a86e90d7a1bbc28b831d230e1a54346832916ca056c0ac90a727ba2e9c481860b2b61145e11980150c7e000c30d86df1062425428b45bf86622b3a28bc1a104661ba4241c6bd171d0b7619490f6802b120c00a88390fd6000c41890950b7e30ac88d85ad0466461c64b88370e1e0684638868d0a2e194462985a30d7611741b886ed253a126416e8baa8b7f06845148c70802b068463889d1139a481c615815717e6585c00a8a6e8907321411986e7213d068611981a125810bc635d95de8343000c31182a3046614b41788bab0c7e2a5c9338839106212ec84a877f03422e0c5ba8c59174e16bc35c914b263a44ea178c233065e08cc3f6823315d6191c28987e121a50a5631f86ee8467195c14a80030d1a08cc241845f24ce20c48b190cb05e2594c5b942f186662f8456c87fb173109ae138826a8467195c14a85bf0d260a5411986570d1a0bc4af98527066619945f0477ba322499a32bc00324ce20c48b186570ec3117c28384e28e9f582c93346578006499c41b870f052a1a3432b95f316e652642808c3925222e3a32bc2950006159c199874f0a02149c2948bd7171e30e422e84c10cad1d3e14a833304661a4c33293c917ad199600192671062432c11986930cca4f24567466584661a4c3fd93c9171d195e14881170d862052241c70305290f8e288920084670a54119848307c616fe3818c5e87c7120c001829524ce20e43f5870300060f8c60c4483890608cc0018623052a1a3436f8839106e20c43f587b3219616fc32b95f306662adc5de87fb16e9195e00183e3a5e606c41f145bf981e0d7488d85ad0b5e31b497292111871120e1198003185631c418388390fd64bcc0d8829507c71a4c34695f312ce0cecae14307a4ce000a119c0030c460a54151845f0466272c4e78c2b06ba0c1c3e887cf0fa61fac89987b310764bcc88d933507c6120c23e86e1074e07f40678133047650e2183d1730a0e1c0c642423380065664848800324ce0a8c288850703421c0c60c41a1906e1ecc41c91330fd6117c311835d0cae4bcc88d83e3090611f40d085c10b7e08cc09981bb0e9e134214ac30718ea0a542ddd509185d0a565d7829517ee2bbc1958c9d0c82000c1838c750b7632244ef89db05e629cc10d82710ec2326c62c865118ae144408b86c308be1a3489892130b5a1ee498085a28b77327430d9314860f0a540ab8bf6852b000c64e8693052a30bc1ae950918ea481c41c88370fd61ecc88d85ad0b5e326c9728c57241e130455f8c88852b0a5418b8a730602000c64e861b13be276c348868f002a31d498a866519110ad6b0586de802b02d434986910d1e1a34b0c801526ad0a560018c9d13be27744ed89d905461a4c348868f0d1a2bbc320832504420c1c63a87f514e60a54617961926ae02d400ac01507620ad417e85ba852b186c2b3877b0dc2264c2e088390fd617e414a92f28feb4fac5d7477ba23646f4370400380061aac5d080030d562b843558003103e319c22f877b17d21a4c3468221107a1af436086c3192a3234625864f0fea14049dc483d80061aac3bd8be9103e4cb4633481f80061aac3bd8be9103e325462d8ae0903f1aac0018ae100061aac3bd8be90d26149c9e48a7d18411dee00186ab0ef6055c633477b80061aac570868d0ef649941898a650c16))) (q (q (ReplayFast.packedGroup 6 0x1cb4385805b0209068622e86b50986188c933929d107220dc41d87eb0f661c3c3f487130d124e0c58e8495106a54342e282d12585026e00a80030b32045414b81c70b5210dc04d868d034214948fd830b021906863a780150006166408a85a90342118c04d858b181506863a780150006166408a9267106e1fa444482970d6e4e8c2d4843701361aac294830b03410a5e00180150b3204542d4843701361a4c14b874f0d1e04345ad8525139d1a3e3a78003002a166408a85a9086e026c48b85250d1d245e04d868d23f51d3e00180150b321d3a14bc917064a000c00a8599022a499c48b82a3052d1a3e1858b8a88fb1adc2d8923329a910de21b801508fa1a3c4b48b8088fb026c199809b002a000c34691fb06264f7437b8703022a222423e85a90b5a16f4627922d0b4a0634851934b03c925a60e38bc8922f026c38189170d1e026c3808ac092371c0455349178d1e245a3a7c1150a0e1d3a48bc003002a04542d4809b086e0c2c572468f81361c0c00a80030b7a11f214bc221052d1a261ad85c30af5118e23192668d0f0c2434484e28caf18dc9c645998e06026a21dc40b06ad10de380809a847f1ad488a4159838e0c5c50e409b8006499c00a84370d6e10ec04d823f106e1fa441a81590b321c1a21bc43b0136000c311823f10721fac2bd835b29d600e400a88370fd220d440083c5086e1b3c36891cd1112133c48d86870cae44c432e80d508721a3c3d489690e351a3e21c87a918b2271c38d46578d0e10ec41b87e90cad1a1e00a88370fd208fc3678889087620d40ac843718aa1a1c64c4657802a08fc3678889106a10dc3208ae90d0e2b122ccc437170a31645d4443b8136000c311823f10721fac2bd8015106e1fa441a883122c6056421b86b30b521b3c08a8475087617bc31e8c55273e139c639443b8006005441b87e9047e20e43f586230d6615ec3678475253a133c25f85a9022a489c1ad8835100212ec0ac84370d261a342cc8597059e0dc421d865d0cae315221dc0150d6608fc41c84bb0b3220dc3f480030fd6489c48d94eb086e0a8c4f680d522622eb204dc0030c4608fc41c87eb0af60d6ca7588370fd2200425d83c502b210dc00a82a3185a026c61486b30c7a44ec91386cf149a197c32e82cf03e2133c06a89ec82b308fc00183c50006056421b8015013630a42d4843b022916a635989ba8877005421b81590b52000c11f843b11da301221dc43b106916a60ac823f086e005400186930d1a499c41c883710621fac25d87e922c6446c41a809b18223014614845f0d6626ec3678115097e147425983710b2e17bc273447f834e08ba21ec623087a499a0acc44502b21854317823f002a000c311847d24ce20e43f589170af511f644481150c461b7c41c88370fd61ecc3f494eb239a1b5c0d8868105da2b4c23f43c592e6446a11fc003047e005421b83c508fa542404d447d8b62542461443c5847e000c31180150b6210dc23e8c2906ba16a464186df106e1ecc3f483c48b53000c00a85b1086e11f497b8c6e88fb11f497b823f013616b421b801500064b944bb8c3a88fb08fc04d80150006188c08a86df08c720dc3f4835d0f660f1631290f8848b18541fc423f878a000c00a85b10b7a16b421b868d08c608fc9b88c73190e499c41b870f0ca226649728371262e315211fc01508c60f1400185b10b5a10dc11f85a918dd08fe00a80030c4616c42d684371112117c36f8839106e1d643d9847d06b215e431786910d1e1934222934114b219f410c809f048a09bc859823f14d916a62d489dba5ca30ea231c70508c610dc00a80030b7a16b42d492e518a9118e00180150b6210dc2de870519310f1600a80030b6216f421b89db19321c1434993c90006188c00a85b1086e276c64186df10761c4c41b87e90f6622241e285bd193218bc4e189c7079617142e182a30a0214dc21580d309d60fe41ac90f908fa121409a846323e50f1600a8003086e16c44ed86230d2628a464188890dbe20ec38983c50a71276e34685ad2b2e005400185bd086e276c0ab89eb97ea071c5d649db8d564fb41e8862f088a48524e5c4f9229116a60018623002a16a42d68dbc8b53117400a86b50986000c151868d24ce4a7441b87b30e1e1fa4aa888352a1a040c07885c505da0b049b482d1040a16a221dc43b1049026e21b80150136162c5df8931838e2dda2c5c0150b1624c4283850b013600544e5830b17f124c600a84c90006499c41b87b3270620ec389883122c6193c151868d092614e429b8191031e276c4f585c30b7a17148c69091126127ae2649267106e1ecc9c1883b0e261fa441c87eb0c4647342bd94eb0dae1a0435b835b03f611fc961800726d1276e00a809b1397272c0e386bf16d1272e35f8bb092eb1c045dd409b813610dc28f809b0006566421b86930d1a424428085112c9a301228fc1571821026e001809b06661dac280874e86171a4c34685292c99026e199864f0136005400186ab0d1a1dac2809267106e124c0ab8bf90a3e222427f906724861284380924081370c7400a80030d1a055c04d864f0ed6140493388371062124c8b1909129322fe204dc30b0c2a25d421b89471296026c0a789cb006525d618e822b062510de00a843712ea1a4c2868abf0229273eb278b589397194435586930d1a0e2c1ab938f0b45) (ReplayFast.packedGroup 6 0x194c1759499063a2eac07f8c7107a208843fd87850ec612ec1c38c97256e09b21c3c4692c9d09b632281df04da166c05c95ee85d7314c0d782eb070e2eaa175c1af18a6142c575832504420cf45d5915905224aa408b82eb0e76098479843878642142c08b877486d71f2c5d540ff835e141c2cc8b5106d629bc3df8387062a2fcc1138333214e1a943bb84e50fa620ec4e68333044e429c07f815313a24f7401986a70d2a1b7c93392070c32324461585a906ca02d4a62835707fa0eac9ec4387870e2fcc1138333214e1a943bb86f109c90e1e147881124b50dae2cc8b5115d642dc418916306320dac414896886d732741c3836a9053432c8b19499066620a45f94969a332314a2ccc59914de254e31582b48f7f32741c387be90230c845d5436b993a44641b547bf8fc20daa3bbc3bd078230ac329912a8b33166415a41af835e2eaa10fc315165106be57587770d7a005c0d7821f18e11dde00b870319391dd68ac8f508b3327444e686230c521662347c6450d1d1bc688586e28c97084c14441af89f214640d74599ab0232420d7c70313a227340ab94e917e606bc85d8c52835f327419485150d761bb44228843235a42c438890a921ee0c545378b51035e075c5d5832125350bae195850b022e0a4417587770f7e455a233c65308510e1e1978baa86d745945d5430587560e4200bc30518be1b6c4d1899f0eea0e1c27d80170c32188c315861d18f629743258c84802f0e1c00b8be108ce2cfc1b58a5d043a0c5ca6e8b9888cf005c2338be0870f005c5f08c190c520e1c59f8467a6ea20c486583151732473c56c43e586422e521c3cc190c52005c5f08b9905220c848c9899f13460c1462f815102aa44d40018775070e11a429286c713d244342cc43878eea005c5f0831714ba2e64148830518be268c4cf8c4322b21b0c08b83e512ce059c1c3845d253a31ea1f2c30518be13b41828c5f08de11c41b59535102251dc7aa4305802e2f844a983e5167e0c5414786f10fa625a441890cb061247d418285f719120c7423384e492d3005c5f0895307ca2cfc18a86e292a7005c5f08a5d27d62e623bdc71506110f961b58c190de21f4ca8a436b8eea02d431b801717c22b6419286f10fa60dacb0c8c5f08be138ca818467077a100419d877a86d7267c4d193d70de21f4c9f6836b07624d5c62f845f09c6540c28083bd259d0dae9f68003002e2f8456c836b281600c41a98b9929920a443fd8c810f06564c3608c43265a27a42938c5e87c30f942f483e0922f15c42b785de870f073494092a705820e1c1da82fd010e0a04058819c9023268c4cf8359250231ec1ae8c190c6e02d420095d122791dee0b38003002e2f8416282c10516073463d877b22211f9e8bd81928f0f254c418477599122e6400b8be118b62b623a7d207237a4bca385c32327991bc600b8be10de20c5c52e8315167e20ec4d1899f2bd630649eb926718f51bc656c8787002e2f848e78b988d571874370468f863e473c0ef91c904d11a0610881d0802f005c34745179d8205d472544e7846e3c5a233d6090d8e145a22dce9d1f2a05d47a042239d2e05d47994017aa12306400b845b19120ccc4d1899f029e054c9ee8033227a139c04f868102ce088c233863315aa0d94346869307fa0d5c2058b728447268c4cf833327ba44f40198223002e2974001829906260b241628ad90c06182c17d82fd03a20d9485e83fd0772021c22b90db190a1b1404d4681813e4f74111801714ba411418c823b04722cfc7ed901b062608340e8860306ca1002273c14f0666088c00b8a5d09ce1a0418c8b3f05321aac71d816102ca54ec7d382c51d560bf40ba811d1e9d1aae14c89a3133e053c0a993dd0066088c00b816902ce383416282c905f60bf40e88365217a38dca60847b1c711a0682281691c65139e00b8a5d0c560ccc34a80030e02429c59f8c8515b2086418c90b704e2556222dc51308b5119e63d93dd0446005c52e8b3f03aa0c640dc8fd485c7000c171445b84461f848b28b988697458c84a84e509c617bc34086f084472e641958ad8802f2b645cc801719121af40ab8c5f043f144c3f092de802f116c59f8b99051a139c63d8635044e268c4cf89a1133a0ccc93593dd0542054c0ab87010066317c642834b0b52320440885690d8218f456c832b03be3fcc7fe816902c6059c12b8e231eee3b6c13780cb055604bc3ba94ad0326088c10f8467002d16a619993dd0c6a089c36e92fc89cf1a3c5cc85a919121af42738c19218a2b622d4c4e718320ccc935869b02ae317cb048df689cf18dc11387fd03621b7463e8b99190a2b643f390e91901116e3558c19174a31ec0ab8c5f0b521aac60c8637190a089c36e9267107220c422d87eb22c6139c2f790e9190216bc58c91308d575424347c15718bd116e4189095107212ec2d48c8524ca0c7414c800308b61a048948c8921be2e6456c94cf1901171604780328b5319344d18631133e000c11386dd02a6053c992913524d2070c97490c28b4b188c8a545998db655822c5c8891912130462b44638006010401f82c688a3000c14c95f5278d10de2d584510b490c2e299906085a318b454041a18c6a51aa04dc6410c3a1b7c41c876304e220249459130802b071c2164003802a026c00182a30b32045428581a0852f39e40c08f0a80b7)) (q (ReplayFast.packedGroup 6 0x270e86b89c28b8715bc2b887050bb1118e2b784630ae22ebc2e194571217242c4e1c56f174611f430786a50bfa1a444e149b5a38e2c0a485c90b08fa2a4ca0745c38ae2118c5d4856f174616c42e189b49387094c1618a1d15922c0a4dcc9b91a5124b601f85750ae6025407b803291b30a4410e89928b6715c42ba820b03d1118e2d984631b3a11f46c3892d138623648e8917e91b311f446c8d87125a23548bf48d98d4a361c2b8869105860b1486b88d8938711f43528691139e342c4e193490589270e4e78d0b067a35cc4e180d11a5a276609e91de938711f46c389c3139e342c19e8d7303fe15bc5a48623162627643b395fb04ed276623e8d87067a35cc0ff934919e604c43bc81c705f1273e23e8d870ae215d416b89ce938715c42ba89c3139f07b46af49c388fa361c151856f0aea0b5c68580f9023a020409d81d3288924b602880531259118e23185b3150a0c545a88aaa936b11f46e2833d15b1118e2d988a1136a11f4352846322fe2aaa4dac69108fa1a9416189b517560b141808335271126d6348847d0d4a0b0c0d8860f0bfa26d44e18256938f2f6c33e49c38d4a118c34889ce936b15bc2b8826f05062b8c5768c0b0c4629bc4da49b9a80634924dad22929d523669a4892c8b6716cc2b8857503da15bc4da81df1ac20cf446c8beb270a2fda46ccd5f1ab223644dc8cab04722ca24dccd5f08fa356c352856f0aea1a444dc8165058a075450482351a852366307847d1ab617f4118944d04ae26e423e869111b2059447f49b982ca510a4dac5b30ae227244e2917f021924b668582d71abd16e630786a5067a429a2d9c5b3060215c42ba81ed03be16e22d9c5b30ae215bc647862323ce2d3c2b8856f191e11f435286910586170e0d88b628b730cd46b045b38ae215d40f6847d0ade28e44968d5b1ac2080c19e833f1ab234946af80d1026a170c2dc89d9192a27742d98a6c8b7316c42dc89b5137229b22e1ca390ade15c44e189c7191e326c2e18a6d862e4702496c571038e302223ec56f0ae22f7c19d8c13188624b4536831f1b3a358423e82fd02864ffc4d08cf5055e3532536cc130ade15c45748ae30b622bba496cc130d4a183c19d90a70ade15c45f5810d0b622fda23ecc430d4a183c19d90a70ae230ac6198d9d182624b419d85710c0a0d0c30786a5214e30ac62181df18322f4423e85fd0cfa0c5c18a8a6d169e2e642248ad29887304c2b7857117462ea42d88bae98670c7c60c4c2b982615bc2b88ae915c616c46044c19821a077c5554c1386760d0c5ef847d1ada360c6e2825f15320b849158d20981715bc2b88ae915da16bc5714c0999362ebc0ef8aee97cf2f9c6e94be597ca34ca496ca390ade15c407f892d19312fce5f983a7074a377a5f9d3111be92fbe2b78573280d2f9e6f585951acd2f9669285951a8115fe311857f24cd2f861d083a71b952f7e2b8857527c92f4e2bc8d5108f633a25e8c90b1392077c4504ab3957e350252eca5d1af52466581831516cd11f62b882170b5a183c352856f0bb2177c4d183bb0e0a0d1419d90a708fa25cc5598159173206c45b18919192905665398159145d11f62b7857112e62acc18b8b6717d62aac086847d17ed2f1e5bb8c2f038e2efa5e2c215122d2eae2b78575146d2e9669382351a592e565ca91b89733183c2fe9116972b0c6418b8b1291b3181430685fd162623649928a0896b732cc6d083dd1b4d2d662b7857328160db427e89d096a32274450917e967f329c69382371a452ca643a887322fd2c761dd89169633081c0f34ad98bfa183c1298ad91b052bae0fd81ff1a892b6634886a5058636646ab8db7055208d45044ad783fe034413e4ad38082183c2fe82570392038c0434acb8ae215cc254839095930c648e34abfa832348a559cdab1a592a4e35284630c1e15bc2fe85750d220b0c9be8681226a02ac12b4a818d4a1a441624a7f8aea15cc9fd4a7d855a3542537c6410c7a2ba240fc0d1103d2976676847b1aed29360b783f8947315c451c85bd0b5e326a51cc56f0ae2541464a4a37841a0742515cd4128be349a514c25703a127b66a985791b992746306856f0bfa15cc1d883ff87fe0db24e7d37d015644d24e6c0f928cd26ee15582ad1fad268e1dc891693432d545a485b1169d267600195f5259926661db915e92ef461c89c8a7e92e7045400b49698bf6528a3d0c3b50f41244e35885051112244c9e2492391121b4a414c6290b6a4eb4903446787a2119a408c653078e10a23fdcc5d27251f2e3268055009e0f1c8c147bf80da01c426f47858c9e1b14ac24777875a0edc20f473b808252322cdc05100aa12f2175c15705d62fd42cd850d17bd166e27c82eb17ea42ec28a8bc885d71cec280877712461c0c5ef850b179211a4b27810d05d60dc419e842d154e03fc95b864503be4e142cd915d0fe21c4484992070dbe28ac5dd861911951dde199873b82ae1cea3bac52f1f451cee39d949917911cee285870317bd1bc6206940885b7015416d45a9878e0fac1a784228b330384074936286d70364806834884db0cbc1988a96835f141c2868c7481ff06bc5f980ff02ae31c20d7c599106242541368c9d06d609b464e850d035d16664e889cd24ce1b8c903961719220c546158a6f27ae2d42136c0ff18e2149c13642eb8d8e11a456b426d95d6) (q (ReplayFast.packedGroup 6 0x15cc1b643ff8c1a15bc2fe857307fd15162b793ec891b37642a2848b091a343a2a2cdd50922345a1c9c05101f217121bec60d0c0a1092182c3ad1595004e0098cf726920c1219cc6970d46014402a84b884f309e400b43059a1a37340098cf702da0c146984337876e1372182c01319ee05d40798cd684f315bc2b8941a823319d42ec40f3809e24b2078c5710ae60c12032c88909a1004e00983371b16040c0ff81fb1aee26d46a7401380ca372419b8d8b0262004c68680ef01e2041439780f30e961512079c0ef0092372419b8d8b026200dc2b885730e521cbc399871d072650f41cb8dc70722121c08c82d70b66358a009c0651b920cdc6c58131006e0144079837d0e5e15943138cd7008e1c5c3a382791a9e0ab408280ed002606ec2e28339196917162ba8573007a171213cc0651b92159407983370c4e335c08186a50d220b1419b8103136a35dc0238d8b026200dc2b785750596503c0ea8d631ba208c413c462780a2189c6a780411399189e1be872f0c4e35dc0328dc90aca03cc02883371b1604c401b82ad020a001c00989cd0e2e00f43a38cb5046e06ea313c051066e362c0988103136a353c156810501da273403a811c8acb03540698d77068e34c21bec0651b921d2c1be854581aa15146bb8b191ac50df60328dc901e60cdc6c58131006e1c740258d6306fa02140f3437d806e01946e480f3066e362c098871d008e335c0268dc7159610646e58dcf0a5e012c6b183371b1604c42b2856f06fa0b2c6a782ad0c4e22ec0c9819b1a610df608186a50ae21a4486b82c681e70e4c1d183971386372a078c33701e6362a032c0650d3a34c2032c0650196031465a8cd7007a013c20889cd1b9e05e46864065866e362c078806501e70aac6d040f18ade15c40f7820303fe37446bb867907721772032c3371b1604c4078837d1b72064c07987250ece1a2419e833702061a9434882c71a9e362c0988d770e3e019465a81691b99019601b823701464cfc42a800f00ca1c5a38fc60f0bfa094a344c337020615bc2ba89b51aee1a240ea82cb0462209c6b1827704c248bc66b4689866e040c54040f3866e362c09887790e5a0be408284c901de372ca388d0c81e30cdc6c585650e821d0c3b486271a9e03cc15180f081e70cdc6c58103136a35dc0ff8131006e15bc2ba940f03aa0b2c6e882311ac64d3c13b8dc704c2103c66b40f1866e362c08185650c4e353c4da8d7703fe1d043bc873f0e5604c401b810505f20bd400380ef01e603c435b871b1a1a205c26689cf104a1b3a313c7410ef21cfc3a3872b026200dc0fd82ad020a0be417a8007002603cc07886b70e3606ec0de871f0c4e1f943444337866e1a74698833b1b720df60bf817b1b9e104466b43398476368219bc37d1aee2f7c6b1803700960cdc3a3854503e61a74698812f1b920ce439a826119ae2b2438d87a9245e01fc03d91bf087e372c29684de8e6b3724564833924411a760b18dcc86fb0cdc3a38bdf1ac615148d2837d19ae1cd465a8089014608c45d5869d1a9d1cd62ba856f25f2353c5ef8d63066e1d1c6d093030462023c30685fd0fa254aa1bec3370e8e2f7c6b185450e56013c3ce8d4f06fa34c40978735007a023489a80ed1b420abc082473597be358c19b87470a8a1e7439a8d4e8f3b013c10983370ade15d402093ff03a24be41518231196a4cfc09389cd1a190df619b874717be358c6a7837d0e6b32d434ecda104764c0a1bec80f06fa36822a2cdc90ade15d406a80c9019e034c6bb8cd7196a34c497c880f1b42353c1bec23126050ce61c98a92866f2f7c01b8d6300962a3c686812714da268c38b83370a8a372219bcd63151e34340938a6d006e012c4d1871706fa0cdc65a80cd01960ce21bec79d076e0eac1dc8dcb1b8e3744247859506f9151606a80d3067335dc1a08d30866f358c5478d0d024e29b401b804b0e6a268c38b86970d4a1a742b886910672372ca0a91f11b8e4d1c1708db9066e35dc06881611a610ce66b18a8f1a1a049c536803700961cd44d1871702960ce42438a4d1b9e151426b433981de049c08c82e11b720cdc19c8d76934734341c98a93134637441cd8dc70816103c6e7818319ad268e10b89a2952715bc2b88a92951f2a3c6dc8ad3066e35da569ca8f1b722b4c19cc0d106712b4e6b181f3151e36e46b1804b006e15bc2b88ad30e2e0e4c4e782bd1ba12b4e0978339867234c2549c2bd28792a3e6b18a8f1ac61d941a18d7703e62a4c6e480d504f62b262b785710caa196c2ec8dd09527358c1a18d7703e6012c01b857121b637444e78ac90e2e03445494ac9825e2a4e1a28d30951f097c1a18d7694df0ebc20f4a6d83e607dc6bb89dd1ba1293624385710ae612342488dcb161a371a51cc04b03ee1c5a4eec56f0ae2515a4e7c39317c20e6c4e1cacb1b8d26d63528691058a5122485c393178a50f2407c60d0bfa29349904799818a0344667447d8b6216bc07f446388c611f43cc8321151d1e66231831d0c1e1a9485345b98cbe44bc355447d921616e45b3847d175a0a0c50e8bab062e26d223ec90b0b7215c45d48a990c8a15bc5d1862304de11f435286910b5e197c407880d0f321c44a7591d503620b0c48c49b58ade2e8c23e86a50d220b0c4da490b8ae22ea42b78ba3175e16c44e1890b1b06118c6b6825f1531) (ReplayFast.packedGroup 6 0xd6430685fd0aaa10020f3c0cd011a00042b785710ac2349c69981191632123c5f28bff06ba311a093c0f3020a033c04686050c1a34d46f18543083d03ce08280c3019e00040788cdb1bbe03cc23d8cf8820b32f40468163194d023606580c5011a50ec6508105194a10440bc8cbe820b032c04681052876046466180c519422c64655840f196e1654093804f1399049e000856f0ae201044d4857919510236093808d0e5d067e0cf806100be1d543a687d703c651b417785ca824f03140468127020a15d42b792f9199600f4302860d0852079ca4080c5011a337c000847b198a05c467041e7818a33640008105023233942bc86970d4615bc66381e7076e111c66f84b9091e064461e41e7818a331c0008105023233942bc856f0ae2079c66f9415091e311c2ca8b191999079e0628cc7000215e4082805f018215bc2b88b19199a51ec2ca87a313561d548a9932f19a1049e08280c5011a1a5c35180f10756102c6708127096e153c33d9358824f031404683ab19c22b2c66f800108f605c4662408d811a030405f41198772189a082c0d10f521e640698d79020a05e42088d7e820b0e4c683401383de08040fe81e6802315bc2b88118801b0e5c38e40018026532c00985c5001a00040088df503ee2f7c6b4401180260ffc2b78573286e0042031c56f0aea50ac97c91c48023000408281f70022003400983ff17de049c12d8d670a6a018a12dcbdf0019079e307856f0bfa15d45148d4480c7018c02f81ef0ade15d45ef8ceb195647149ff81d1054608c40f3410580220004031805f03de003400983ff17de049c2b78575285e340c21e93ff03a20a8c11881051986079e99f9490802300040069431087900061ff81670002203c6ea8011024e004c1ff8bef1bbe034c6fa945519fa00dc9a784388023004c2b793ed0026502c00983ff17de2fcc000810519760034176825b03ce15941eb81271bbe034c2b78575010a059ca2a8717234a02a411881d11aa208ec6d54001801a004c1ff8bef024e000429a801101a20d0c6bc4011824e0004006801307fe2fbc5f9880f03ce04dc2b785730a8a00dc38b8069234a1e941b6801307fe2fbc40781270a6a374c1eb83f51972029400884c106ed151609380010a6a004c1ff8bef0d390006009856f0ae61cb41ff801317de2fcc006880f000110e63a08193024d00060f38127026e0bb40098bef008615bc2b9940b06da01c41fa943b04b61c5c03491a50f5a10e46e98cb9014a16140008cdb091e2734688425b806e00e401a86791945079e5ef879c820b004c1ff856f0ae650da006c01307fe15bc2b98105001a079ca1b8cc283cf004c1ff8105001a049c5f7856f0ae60db41fa8cbb197232bc366853509fa005a082c60f0ade17f42b8857503de041410181fd03ee351c6ad90f103a104160f785710aea36640fa81e91ad9003608281270e96004c1ff8bef17e6003409380cb006a004c2b793ed04b6376a006c01307fe2fbc0068105024e032c01a874b17e6151412d8d8c801b041409380cb006a1d2c00983ff0ade15cc00681e719fa0db49f683d71baa4d3c39287d08d3b059c67c41e78d9a005c009856f0ae613f41b6400d820a049c04f874b00260ffc5f78bf30a8a00343668b59002d00360068dd4820b049c3a5801307fe2fbc5f9856f285e1f94a1481e71b2600349f68dd4801b080c09380cb006a004c026934f0e4a00d438b872b0ade15d42b9940b06da02141eb80a5105a0034118810503a229f20f3c12700260ffc5f7942f019600d434b874b00861a8c2b885351b1e1b34101880f1ba64d3c39284c10d3a502c66d8071010a27340f384b917ce3142407c54500251f960b383fe8fa316140798cde8cf332a4a188cae87ff004c33c83fe8f5303440658cac8f3b01340258d648b6716cc6eb45658aca004a21ecbdf23890ffe1ff843c8e9704dc09a8d928e6b07bc0f391c48e5f034ca31443d8ade1834009860515490ffe21e8012824f004c1ff8127087b1594a05953b13a104ce9a894250b6a16c46244127824e004c5f7843d0c0a15bc2fe857502de05b4a058085068e0d14540867d03a6519438f8d83198636646db8d57047204cc681471f8ae22d1c397847d0b7a2d2a1ffc43d024e1c7c00983ff19c2532c5f78cdf198a339430286a50bfa1a441a3834519aa0b1433e8cd1055650821ffc67907fd10f62e28012824f1c7c009856f0ae63324a5981268267183c352856f0bfa1a440d882ad058e095421e8a00824f19e4079949d1a6a1cd465380cf19ce35041d281331a4607f402780430c0a183c2fe8a2b0cfa2cfc12a886d139a3414093856f0ae61cb441647358ae615bc1b683f51a7104ce6a081331a52080c33c8d35074a15bc2ba8573299634dc09c86cd0e6a4be45d58ca704620db49f680cf07ae34cc026882c8e6b18142fe8a2b0cfa03fa099cd410cf234d42b785750ae6083c9ff943103a20a8c67394cb1a6e04cc39a9437006e08c41d28ca7019e4cfc51c81e71a491cd6306924f0ac91cce10b90fe8e5f15c4a0f8b468e5b0f5c1b6472983e608e4130939c8e3f004c33c801301721814306854508450ffe0b5816d07fd1a762b7857306da378c1eb83f50b0a32e2313c56f0ae2189a344c399294119e61d8940a8c4f19e48fc45c58ade15cca5945b39bde123c68d45658ade)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x189e2de85b113791776463827110a5167e02080432b52163c30c94ee870f010402195688567167c159838723ae177446d43878566167c43e846110f10ace2cf838700860acc43e887910a20a4435e83230be2586444342b38b3e0e1c159861d0082010c2ee88db10b20c9c8f386371146109c00195f511e60a2c91889028bbb25c4159459f85660e1c2a1861d0c7e1614313859f10f221dc35e8319065e49222cfc2b3070e150c2c2862704e218fc02080430bba167c31987b10b19177615983870a861614313863f063217744514627856618fc42888590bbb0cb4a63459f8566485c418909522a2228ca6888f28a8700f4020822727a90e1e1c383310b3e189c2ee81570a85189e159861d0c7e007420d914b0fda239caf888f68bbb0acc31f94c711d1167e159863f298e23821c3c2b30c3a22049038831212a167c8a582952252223c28086bb1106144c1c388868b3f0cbc43c45438b3e22049038831212a150a2cfc2b30b3e25c446d459f864e167c47088211281167e159863f240e20c4a63909527f2240a2a1c2b310fa1c2c43c44d78e2225f20dac31703690ace15984d70a85160e316859e89af21e448186b10f5e00f402188430e22481c26b454391fa0ace02185430566224c07f882122a2247c42185850e22231c90390b71276586443542b38d7a160c44b882110fa225c03a803d0082010c03b881310a2161417f8877216e0c641778837056626022e2c0032185167e020804327bd160e2a1859f22a2210c3889207007a010c2c18a591155160e84985828b3f45444218711240e1af403a804300ee0a8c85b82ff0b3e2504b0c88708b3f21143f4803f00860bbc36984bf111213e481a4543807a01042a1859f0b8a221c459898522a22084421890d0e22204c85b88608b8b1af48d3870512e5167e2a186bd112625fc2cf88c68b4300744ad95f11379167e196828d0be1161600191ca8a87160c315854300061af401f80412bea430c145887d121a0cb42f84583800600fc01e80410b062084861885d1036247a2c1c03d008203fc40d88708b03201c2b2d12512f9157e31f832f298d157601f803d033613e40b9455790620c1e86590950a1a0c1a2a7ced31de614d477b44618d7a11822a2c63f0cbd150e191831711b1135e52c88e0897b42dc18c82ef051a5722159c76f05de0a349cb82b308f63622248c63f0c3a4f0a21ec47b20e510e645f85bd118d106e1e087cc87ff012490643e988624eb21c9c5b513510dde11c8fc886db131435a86d286d31eec90443418c32188c30e95a91359096e88785f70d0d09567b582af1f11092e7d695651da106ee41b897c81af1acc2da91cc80bb188c315886680b723a445982ef130901665dc883480af22245ee400b851e18a492240098096011c7ac8f231cce002402d8e130376002c317863321f6035c78c8f6900ae3cc411b886d10d201742bc8f5f07d23d5a02bc0db25a1002e0048f59001618b402b80591ebe012c79181bb0012002c31690fb1e32016c70983dd10be24dc11b85791e6219b47b4405980963c8c0dd8009001618b487d8f1900b6384c7ac83ab0ce619ac1b48f311ed23d5c11b857910d1002e0238e671eb2002c02d8e131eb2092c7b4805d127a016412a424b849606ec02d8e130012011c733804b1e46082c2c085831eae3c641ee885f046e3cc406d828884ab016c7098f59127a0f749998f56849706ec02d8e1300963c8c7ac90fb01ae3c647b4805d135e24f42bc805906d23d5a0ddc05b1c2600240258f231eb218dc318863501ae3da40dd83ab00b23d7c02e893c8377002431a8637008e399c7ac83691eae002c7ac804b1e460024318863501ae3da431b805b1c2601741ee893c81af082c1d7859f0bb9016e02394511ccd01661d583a91ebe0f747ab40579eae0ea41b4400b881e3d7a004c0471cce002406e8f5f01ae384c06d8f3100fa012c7918f5903ca07ac10281ab0b42167c78c82551ed219f411b805d10d900260238e671eb2347c68e841b012d001e02b800b0012001c0028059055e016c99b405d80ba196c798405d8caa011c733804b1e463d6468f8d1d01b6081c144805d082a43d40258f23008e399c06d8d1d1a3e3d6402e85a1012d017632a804b1e46011c733820701b60a2402e83431e7901761268e13008e399c118800500b2017499c8f590012347c68e82310496105412181ba849708c412581bb9e8e3c6415481ba83cf18ac4d8416d83fe207a093c2ef252503c6078808d02c205a469c40f39bde03cc67f41059a6e339c079c47b000103c6046800106b2041406680f301e2349c6be816d14b903c608280c3011a03040788341245e3322078c127023203cca0a80f1011a2c640f383471a5215c469b8d4117ca1b345d341e796320d1c4dc4127824e0412079c10501e6049e067808d1a6a03341a38d7881e7096c08280cd0186333c207812702920edc07981e684b70d1c09341e78d2e1a8c20884bd09ad049e08280cd018602346648d270822103c046811916322f946a08d33009e34141db80c100020d6434b86a30ade15c469e84bd0922311c4ab8abf22a608344da8145133103ce082808d01e6049c2ae854f1a71049e067808d0abe34d2079c6970d4603cc28e84b681e7041404680f3024e096c1b681e71a0a155c68d436d9a6e155c6f7425b8002) (ReplayFast.packedGroup 6 0x194431d87cb217602f4210850101ae260c44a811126e1035e0ed80d712f62244198919481af461c42287e901ae261c35c91a683b725bc445899702230cc422f91e1108644fc27140bd817a252c2bd864d13ae2284304804f00d60144037924f10ea0a241388e931e5e06040ba901b067e3e1205ec57b0ca2272432689d71142213c4d3843104ca42ec4b5805500a6011402780511eba400c83b8eb30222044c0ee81db06e60dd405e884084cb15ec32689d70c3e269c21886511392228431d804f00aa014c4c783c1200641dc759859504ca200c32e457b809e0154210850108460f1c1e8894b24f2263a2aec5fb0c02108a2a1c17b03023c2223cc68d0d2612e223ac315215d10e6197832911b9109e09b81350da510760bd81771ccd0e4e221920b084251449aa439192fa44948ed438781f24eac91742e7883a42e2163c003058d0b0e00c923a856700d40678718856301fc03e85e083731fa48d686b705de533417285ad132901e613182611ff901de7498e8904be3aaa03ac63104ae067430581b1138d01ce310821b04e208f202ec0030585010e06380cd1c110106444897309822f2a01fc33b24d500f600c805121c5007690c950280330064001801d051657d200ec03d0c460074021887904421a1c021801d007e0c5c02088588087010c0e3801c8087007401f803d0c46225c4818221063e264c18b887100830d0ca9f401d803a499c01e401d8372236c49286b710fa0acc494803f05da01dc00e81e5007a188c2b38839106e1fac25d87e91032535408695530b5a15ec23a86d4807f4b1400c403d837200f443e804300322454940885d0082109c316891f04e2190400187b10b1d00f600c82b300ea01cc01f803d003a0104021807700f20ac402e9281230a54fc0f288f30582206c137831f05da535c4d695530c8211e44d4405d85620064020804300ba0b9c2138867062e0e4c47942e785ce21640e3887085cf017418b82b1003a01dc0f282e7101a0e1c1c883938e2a473a1c8c8f30c5a23f21c3c01900060acc03a807300ee01e432a864104e2197c2cf85ad230a26ccaa9839285cf1c4437042b18032010c446928110a219ac18b909b10f1017600c804100861864213805c8373161400c405b9cda099c7b9401f9cfe09847bd401b8c2a0ff200cc43903720acc00c89d5003624a47e282b30032227400d8929087220c4865832525b1006e15981b90032275430e8439113a190400f801b134a016c4398543128e481c21890e080b70acc30e889d0c8242dca688839136e2004330865f086216b41c38946803f0acc44e826f04e254fc439401b8566006444e843900ea01cc01e804300ee01e400d894708860f1c2a183fd10e618cc18c821b216e47948c2401b80320acc2ae95091315006600c88970032016c00f826f04e254fc4384019872210e400f826f00ea006c00c83332a7e5264428811f11060c6485b88370ede10e403a803d00ee0bfc43c828d05de045c15882371c1d006602d801900e602fc1c8801f04de09c4199953f087201d400e807703ca0bfc42c82ef06560b9a270c61d2b390e4602d861d0872007c13784e1072221f418a94dd2a7e19aa1c8c61d09c209bc01e804104e20e440ce885c89c321e4ace88da87230c7c8f3405b80b606e407f8893003e10e403a80730032007403b80bf03ca23f417f828d05de1adc1738333123e0c5496c882b0f061dcc2d042e79d3209847f6405b8372224c19588fc803f10e40dc801f063a016c449833311fa247c947831525b219b43c185a1235a045c36182e706830bbc07f405b8c3a007c21c805b06820ccc43c81c710f90d0630e831d23ce190400e80770666079446d82ef0d6e54049ca810d0b5a554a02dc31d112e479c1998924803f1c0c020804309c21a3403c81b900ee1b142f0858f003e52641c883410872194c02d852707a2107c36f842b107220dc40087e90b0603fc47e89ad0c4e53322c1c6610cc619041c9889680b706e42c1888712fe016c4c288e92a0225e22c1c67303721b7c41b883122c6160c07f895b135a189c9de4583887206e42c191310726240c4b089bf051a564a2c1c5ef0c82462444144e18ca6006403980bf16e61404af99543293210e4270896111ce253c093894c89c301d400d811f00ee00740f2867908ca138421c81b901fe224c47e82ef0b05138600f80790c3a25f441c88311002458c27083bd0bde44c433085ad0856024c2114679910e016c2c188e88bbb05ec0c08efe8b070cac08b8f2906863cd223cc6c129e510e621c8877056623540dc80750036007403b833d06660ceca9f81e51146047445385dd234247aa21cc2b311aa1c0c45c88cd0372231c30e8075003601e4a4c88af09ba047c262850b08f21b14af988b3240a4ef445585ad070e10e223cc01900e602fc46681b9118e01dc03c88c30bc216d48358eb903023d920dcc03d0082206c03a801b003a01dc33c88cd10e20c640f282ff12060a3423c89b3037204747e04479912e00fc02080430c5a160c2c689bf0b5a1b040ef87211fea11e476c4679856619e438088d48cf31c0401e8041103619e2343c325132519e6159887305660c6444e807500e60074020807700f2079448382ff05de3f347f581b903be46142c189c48ce704544cf466d84421a3a1c9c627072519ae110821d10a1)) (q (ReplayFast.packedGroup 6 0x1df60bb8e4c800b469400280a28e6312bc09146a18aba0472303c62f18ed17fe30385ff0d4214cc489816719f51a862ff860711f214b46f48d010a6a37cc1d694468bff181c47c852d0bfe1a846f48535284e37ca350c52d0a6214cca138de08bff181c2ff8d970a6636422ffc89d122222743038de90a6a37cc6fd81030d420b142ff91f71a3d17fe6d982ab025e184c2ff885302ea1cc4671877d293a05a46c08257198208e48cb90e6913b181c47c86d90dba22746f485351be612a468f8177066a370a44ec5310a66378425481791a25143e287889c8c0f243469f8d3b0db61b6430986110c0e17fc2868507120e1094a4e81691a5e095c18b8a54922714cc6f249118db614b436c8896921b184430393cf0849241e36d86d90dba141c5ec49038c22181c21248ff8db21b6c29548fd8bfa18341fe48f98c0e184420f48f7849254aa479c8f311ee08040f98ff091ef23cc7f081f7201123ce0fa820303fe3fa2474c2ab055e3f3a473c2032b1d238610381e491bb131431d467988be19e246dc331065e2a2246ccfa51d5205d47a648d58d9212e204fc09f07c12336329852910791a3eabc810c8c970ec422c44e381c2192a161c68f2255051e0a380e705851196232851109c5232e2b786350c2d06d610e81b4918f4a8c8a841a1a5024a9c90e81a1076a0bf41404019809e0062461c6070c22108a45fc03728710d061a0842c91570204a6c4327864e22aa45eca13022e290245dce3107ba40ea45cc28f05222c0a459c8b30a0a142451f48b394aa140c52548af8d7a1ae435d8b7e915721cc51748a7979a140c5ec48a381b6021a44bc883112e31142888c6091430f1c3288422889b014c1058086888f113422380868a1f143c28285091645143e597850f164922765a08b370a062cb244bc5132bc9224e71a837786ee08d411d8e2e86ef0ddc7104891840604d43f3c7e705f1223e11d888d8af20f0a443c07f010a0a22441c50d0a16141c61d486d865e0cc453a4327864e21b2440c32b10fb0c941988b6690f32aac1978a8690ef15e41d0930e90eb2d9c1468b1290e70cc44f14871866229da436ca1d063e27ca193c32706462782435c64d27d1192618a864890d33f5481682ad1dcd219e19488658a1a44da1e1c3c314ce285435e8a651042289c0ab95d3149d218614d81d087870f0c3818a56878729941e18a27038e28521e1c3330786526452143c38786293c1998a650e02298c2628bdd2c3629821e1c3330e020f0c41891630a0e52648cc8a428d0f11a4343459783fe46d2244c6b50fe61fa496a859709121b3a322c6452bc5217e14c803f02ce15f242eceeb055a3f6242cc2ef0d6e1b4a250c4a109a921560418a948ea7187c218904a84ef27f418b8b08801f097c06581f3273a09dc00787670ea60782429c0ef28b50f6630f880107b217e20adc31502b517be06986d30d9e109c93845ed8bde17b4b1d48418a0a210437686ef0fa64baa428c1692175213e106805c90831414424883b0dde179436f482b827251ca413c3c1277e481a40fc091016d204e1389512880702d4201924e901f0fac056867e8edb038414445cf8b9e1ffc3b64485807600dc444848490070a6401f921c8fcb07cc16b87d185564da200cc01913311f3600c917e8f77006453f42db80320b6a179c01905e51ec600c92688f5b0064ad8467f803219fa3d4c01918611e7600c90bc8f330064a88478180321e023c3c01929cd1e0e00c94de8eff00648cf4773803253123b7c019264d1d2e00c93d68e5f00649ad472d8032454a395c01927f51c8600c90d08e3300649bc4717803247ba38ac01923d91c2e00c90988e1300648f4428180320a0236ac01923451ab600c91128d3b00648a6468f803244f2019c0190065021e00c80868d131dfc196832716c91a1e36c95fc8543006435082a1053e089c93445cd80320edc2e646798a5a244a1b5c0db06d50036026800c8ce70cac965466d809a1a22335cbd30001198e14c899c86cf184c1b3463b8a22498a313c50924b1186600190dc8b430e54a5a459f85320172003c23b000d161623593e688cf149c23345838c5a2fc22bec00311fd15ee00192748abb000c9be42c980060b22162c00305890f6e00186ac801301240044375800640021b9c63311950d9e30192368243000c09043038d624c6204ec60d01390996a1f800083cf00641dd82152345076e00c824925f2023ca9581690cfd0036069800c82b71c44858828f26ea17ac18141118f0e481a06bc5f70bea117cb1d40bd809e015421085010aba02f406b852b07a2108c32686510222266c44a895d26e20cc48f0884510861ecc3889207127e056c1fc4111817a035c02a804f084214ac1e884230ca218ec305806d00d601bc038811112a2222c4cb86bb0e12211c42187eb10021c4430e86e103b626442d7857d0a8a53c40d8826f290a21920edc61d02ae24440f3959d10ca46bc45e4111809e015405e8421022214042b29186822302f406b8055009e108429583d1084619441c8895881af035c05e8111217624cc027805508421404012807106ce01b4027805100e2137c4c386b1111241fc8388eb51ec20f6c0c092c68223013c02a80bd084214040ed842302220ef40ee8843227e13920eed1870bb623e20edc64d0e0d0446364958481af015402783c70846) (ReplayFast.packedGroup 6 0x2e545f0833d17be0ca44388319064d10ee1048151087611242278709028643fc17d810a88770cd49e8420982a21b6c318828317ce0bb49d8820908ae2eb419d850109e213cc5cc864d044a19f439585ad164e526c20c838b075e0af49408b1b10fa46a43218bdb04d903ae05880ea84132f9c21593b117561934224844f08760894917836f29361e1c28083350cea4a9c10485a7109221f62c58b491f6908261048dec909322bc4248ae310fa2a2c26092b4964f0a0c318864d0cfa108c1ab94512646206a58dc10d062a2c6c5a68059164d21264248475021a010435c92b49093212497791871699212642188490e221c4c90390c1162910ee0a883d1175608943c3872b09e210ea5f3c28317c30cd41a44873865221c418c887297bf419c83185351f4d2f6e35893770da12f4e9c594050cf92f4638896169773414c7cd853120ad2eb68298f9b0a6a413a22bc457175a14c4299907e88af3ed47dd852f1f61114e22b8453010d21de0fe8876976708940194bada10a14d48444bab8db645da5d3ce7d03023c3a4c9c66713252e66318914e96ff14cc8364b59976620845b54b51855a08dc4fc49938cde185a016c02d005e03e44c94b4b87760edc33e4b49969205dc0ba8eaa96933d3c0bd8e64968f3d7c0bb9064968719342144b4181a2032c7174b3f967e3e140668e1a967f03440658e2c965f00041d083951bb52cb6027805508410a7614d829d045e1ec2594c64d20912c968ba9186964718bcaf04b0d8c460f0a571c32115b30cb443c4ad38f360dea565c271145d0a8635282a094ff4edc738492da18e29fa45cc0cd125921d645c8874902718844094ac983e24cba063c0d1018d23361e788cc8e4f0ec439343c9879258c22c2c3cf0b092a3e3209544877f07341df425b8a0e096a414c63d10511eb636487ac932354844c88a8e8bbb3a3c2ee8e5702ee39b2273c4e71c212696198832910f126460bc817d1cc9205640a8fba920f269447c890683f701340238eb0835726440fd4093a6de06ac0494abf85aa0b4c7904aa5874a172a4e1c68913862fdc18f8bae93871a2457749579386255a2a2d129225a151254acfbf1f0e196c7d94a939526034c068902495273e1c06a8fb2951f3aec7dd81751ecd29fe10281ed05360172186c30d066929f67748ee505523b5a536c12f1dc929ae07393428c37186c31083c292af5164610494f8336135205bc0b72a8124364868956925324a44a7490d921a547c7984a67866649aa278c4f129f92996a71847294c7295c0b94a3986a611ca494c0d11251251e0fa8ff889bb03844a3407980e201b426e407780f201dc51c901a94c305dc0bd8e5a94bb13ec91e47e581de1f9204ed3e90139289e78681811cf524561e883c709fd02de48a8a271cd1023e04780b68037180c00d4a5789d613fa527d0171efa05e47934a4d8bfa18341fc4a438bfa1834200486190c20b124e6c9cd1f3d218643082c09473099c7f24a2b8e5e0b12514c70309a9289e0bc8ebc858f0a6c1634a1580fe01ec26d499991e6262c38d4995807600d44ca43d587aa00ba0fdc1fb13323f0c0fe9008940302149af49af935e2e742da8ba08c6b18d49ec49d5842a228a03cc07900ed274612f82631cd5273e09a910484b317f43078258939b3df432d8f96938f180493749c58bf658ca4e1c5bd0b6a307215dd489057605724dfc69d084526f618b8a0285c33ccc81682e11fd51106127844086c719541b185bd168526ce18a8a2c84ab09547638ec905523b2a016c0290059247e1db891e92c325844d949b982ee05d475349b78b7a29aa0f5c1ef03d623ca123c9b7048d07ee4cc81fa936f04a409a8f250cb63cfa4cac9951c51258606889609367258406a80cd1c3126c67bf8f87030a3bfa017c02b005d26be2d785bd174d26b60bb8f6693572acc59f83c2935300040ce8cad1ae6360c4478d44934b39fc78881811f55268e16a82e11fdd267e16a82e11ee923dea9588f724fd00b6016815c848b180c1224247825204d479b41bf849e091c0df869d0c2d261602489848a8739842a18f4a933b034c1d291b4931701244c5499b85a63bf2063c0d5018d251e10a8946933308040fc81ff13223f4a4cace410cb638fa0fdc99103f5264ea3c8032932307bc9f888f283f707ec1018fca931701340258f1e930b012c0238e549303014c103808692ff25fc78982af1e65095612a82ab055a3db24bfc2ab055a3c52429ce9902ee396204ec09d0849171e29985352051170610188528b6f171c2e085b71919228e02788a292f30c8454c497183920bec160496192c2032c0698e2a92c338540678f80929f253c73680c31c290316062897112c1256e4ad8e7692e3033c0648e0092c338640618e76818b032c06980c51c0d256e2a18fa2921b05d40bc8e948efb24343be8e468e6f0ec439b49579cda3bfc0c18f86929f032c0628e02929b0eec26e45b98c3a16e239bc0e30e6d212e4258458818f031c73b49478bc21e14043494187d651fa49ec39720f524ee02a83a9010d24de8438535211524b611b80a8911b08dc4464929818e033470049258e0e137419d9498923f14a426e400f8472003a48ac17d02ea3da2489c17d02ea3b12488c1751c2524360ba817b1d85241e0bb8e6891f305d40bd8f528e6f0aec39b489d81ba192a429c3a72895))) (q (q (ReplayFast.packedGroup 6 0x51941bec71f1bea11ec681410589fa150429685c3020a4c841be410582e2514c03194511862310c622800100760414a1691b498ef31241624c71800200ec04691b498d734b466a817d1b612d6e47e800106b215bc2b88b5b18d636dc4ab8c1e96a31a94162938711fa00041ac8d7319e6352c6598b5b16a2361a447c0010ade37fc65f888f1aa931ae0008d4b0af236da631cc63040607dc6ad4c639b3207d46b648c589f60572460c50d08c522e66618d031aae35b445c823926764c0a2d2c56f0ae223042d288c498c3000401d8d39139e365262fc235047232a22b9c5750ae61cac27f4ba5825e04d46774ab39a462acc5d283c298670964000856f1865316e19d90a6911b00042b78cb31a9622346db4c538c1a15d42b984ff14ae2d0c3954c4f811a349c0668ca6989b295c0b488fc989300041ac85fd0aea083c95e4c31811a34d406a8d2695d730c457581f91a8d3116000839d073e377a621d45528b930f66fc8de30a6634e2108c21100b930ce6918d2d194e223c6a04c3195d635ba220c07100d61162048c441012130ae26a8092983b16544ac4c1980e201bc48b44b1a03e123c79544ad896212b42bd4c13850a114a605d18b08590bd601a84f2858f11fc163822e84f707fc13d91b105e92fc609a8bf098130e748e04bf38db643920e9c9c5033a271c89381d297e304ac09c8f0a97df101c4c94be79f160b5c7bb422384463e2247cceaf11f23eaa5dcc083010a0bfa49ec20b1bd9173e37d83488aef0e941d1893c88ef173c2bb84771f1d2cfe50094bc8b0f06742c3825684c7098c5dc46d38d624e443694acb967e2f62170c6b717cd0b4e16982e11e820b5c7f94abf94a609c4567494795962aaa16ac203128d0b4e17082d505a63c6a4d1c9a3157e3cea536cbef026a29b25f7cf9102623b425f5c6a709712f9e3598ba884c7097c1314bdb9fe6402c1308e9c970b41345ed8b84894f00cc38a930c893b129c24e4af795ee2cd25f0c52f1f05173e09b85ce93ef27dc50381c713e9266e4cd8f0091d323a476a82a91dc5098e1318e8695bb16d42de8adc84cf3fdc82282671d3d13461d184d097b714c42978f9697734f847464b09a83a03fa1b4c50308620da257ec10d038e2bf257bcb09038e2bda5c2d0510a6a3e725a6c4c517b92016323821b1009160635885809687013c02a8b428fdf16d43f74b0d8d761af45864b4996f2071c61c4b3f98ea071c5c842418c4209c410d8240964f28ec4108a0c9637071c5b44b0d8d622e0a498c931185d2c2e35895da95af300c4108b6883730a340dc47efac8e1fbc4094a378fde197240ec61d0c7e1aac9e18839106e12ec3f485b5103a122c36748c78b5a231a513c6c30522206242ec85d20611ca6044872891fb00041ac88fc839f083c0e7487d898221f2325c67b0c9521f62648c028baf13242608b2a805f15f40178a2a8bab175c2ea8086834f069c51b46098c02182433e429790fa0a5a4ffc9c5293d26b6301860b0cf924464898e508127244404988970a5637e2488c7bb012522ce70e89111c15229e7568f5102ea3ea2441cb49144e56fa439c6710691091e12391b48ef71dec18c91ba8ef72c2c18b89fe8127024c4b94727851e1dea336d59d0219173e09681391e0115de09a81291e71143e14385ce89e3085414444099d6a3acc29a8e7a8127024c20484f10aee45645dc83d70a1e05943368873110626b47dd466d8e4e00d422b833b067a2cfc4538239116602a484490410e4a07fc3368991081e41f2287c45702e611142874871846a181e7428f1902ea3dc22e7c3c70c9a181c142893b084513c6204857708ae13c40b9887102a6173c06e80be90e315dc204845709e205cc07b8093248e21c2453d02b204e14c47c248718aee102422b84f10b9e05ca393ce451c8614c470d45cfa91e2642204c4090e0d143e0b29401110610f2204c093081214ac22b4409888a0a0c3188093081215dc5dc833b0b9e143c36e814f044e4f743d8450f8a1e00bc39345cf82e603dc438450f82ca02c421e850f08920bec17e8086887b10f48444577812614aa204c0930c6214ac333857721d6456420489908aef024c2958bb90cea0a0c32a8231164e15dc953850f16364104847902b1f76422456b81ff074e173a287cb0d0a1e0c544534b27812614ac3338675050618c432a82312b6a220c8208dfb211e40ac7dd908920e604d40ff802d01a20e9c01d800923812c6e820908f0d9a4222586d3f5062a143a439c87320d92b8e1d8840093d727ac07f496d80fe25b24bcc39b20e924de49b8fbc915f41fc837847b1de121f60bb817b1cc521e67db81771ec510f621e8ef890e7419c2988fa690e305cc9b0819c909325e443c45c18a1a142c2d4cbcd170a071c62b44f382721702278c0e3011d11de0958f0a887713242608ac28127024c3834413910e4d72049c15701250c9e23f822f035a0172104c3b107560d5a049c209064e4d5c31795a10166115c1e683cb0db64d04326862f07f25144048822f06ce16a420990ed27da1744049868d08ed0c9e22282088383070402e429d8c562c32048c617012211fa104c20908762eb414e833b17be0c9c18b888110f10a76104843b08ae13c427981550db619345f086710c2e0a7423f805c89e310ec5d68209172a13c419d887317bd13c6104843b175a) (ReplayFast.packedGroup 6 0x49b640978002025a200c00122010ffe000861687eb000435443af901a19821bec62b10090dde5a48bc086b71fa430e863d2a362e6c5ee956b0b6a4b540f9804b099a1974167835a84cb099407f435b81aa20aa1a6c32b2af10ce63f18d74860b31cc2888c5485c30cbc9e642bd82f63cd2150d207066244945854279865e2a32132cc73171a20845ea42598a26004a12bc51322dd094e4888e48848718f4b2141e99d3602dc36681d583aa54940be81791cc507569428fb6836b1b9c4d241aba12a20ca0d3c5bd16c505be0c2817f1e1105ae912909d069104ce18a8726824314b42c540fb81f6048208cc0e90c950416285929081e718c415040f18d620b82031c243034d004e8ba911f100d00460a58924800f0fd440740058c5606d2000c00100e201b400984df000d000600980070f76000400881490c0a17f426f834716950006002837d1bfa004400083590c1a17f4031816b080232f4535810507ba378a031c0051bfa09e4008814900020d64302860d0ade33fc93e929909be135416d83b7090e375c5268de3020a0994218843300c6319407f81310cf21ddc294846280f3141c93c40078022057c0034013833600460028d390022004c07980f1090e01e2078cc1900aa2cbc02880f100a6011400280010076346c6b58dd71bfa04a40fb834d0b2a0236569870c8023001469c808d0022004c000835909aa49f494c8487163a25cc08c808705b60edc6eb8de3187a01341a68bed1a3604a40318a4d0265018e0268001000a37f41d0803b0ae215d41ee85a1197a1e6c38681e900c504ce00080051bfa0e8469c808d06b218142b785fd0aea041433e816f257a52940998231197a50c458c8c63105905be00083a1000a00ec1ac89ed1aa60d7c0fe9238826700142b794a502e504660008005163a37f41d0803b0ae215d409281450296050467f8d951a3603bc10183ff05ae07a46b5401180020d640028011148637bc23d93fd19fd00460088119000a004c2b789731a7237bc298800111120d7493c87bb18cd046600280130ae215bc4b994131a7237bc2988df90816375c0268137011a00041d0803b0d2e1a8c082895710fa19ec23d8889097235f467f88770402441c6a982a328623182008c011000a37f2008c01100260014a09897281e70ce460c805500a6014400285711bfa35ac6eb85b31839004e009855b01e504162b8856f12ae307c23e8c2481e700140098d390a8e37e4a19830502f2346a009c705000a34e4009854b1bf203cc207817d19c103ce0028df90ae215bc2ec8dfd1bde1a5c35184b31bae122c0994013800a15c42b785d91bfa1c0c2318d391bde04dc000839f000e14b41ac8a4d0ac6099428093491a36004c024837118e216dc0fb89771915004e00285710ade17646fe86970d4612e42d99434800f03cc002c163000a041400380130c1e1a9408c86fb0e02429c0118021118a110208cc105000a001c38387cb14ad004e0028105189a001e60c805500a6014434b86a30ade15c42cd8079091a25944a8895512b216c4a348be4800b059c0b18169020a05bc00280130d2e181400389b518662e9447d8c3304b200041ac8707293a19ec58c8735121650b46388c6b1182223a009c6050c1a04645378bc4800f0d0c002c0010076183c2b785fd057a05a412b8c4f03aa06ac4d4888d18be0f0c00383a10026094c2bc8655195233a413e812f0eca0014a0b400798be00046ab8d0319864ac40fc8007025e0d6c45f42bd82de041400887cd02d21a942ba856f0c1e17f412b8681059215c42ec8655000200ec15e8b5128ca2bac3bd870106922304231831d1a7a35fc6f383770b4a2e941ce9416857b15bc2b882bd075e50ca0b7c16f068e059c2a9816f0ae6046454089b50cf60cf4a32871f1a823714208817b19c915ce0828c4c8aa70d0c0b7401982960062129c56f0ae20f0c23e89b714d105be0b3816e8357183c2fe825300020d642b78ab282df06ac08286050bfa15cc3e6816f1696154a0b7c60f0bfa05bc12b8149031a12fc28086a50ade15c42ec81d5059226a4446877b18be14e438383450fbe247ca32880111fa1c7c50289f90ea6280a0eac6a50ade15d463b81d48ae704142e1800106b205a452c85728b8704140d587070b86052c48f8c4c86fb0eec94c89168357140408287cd035605bc30785fd04ae0634352856f0ae215d41a282c503aa51944b985cf1352223419f866b085614ec3ec909506fa1c042319187137a04321bec37d000119ae4b9800106b2181430685fd0cfa0ff4383871f09fe4ed42eb8df48b9f15d430785fd04ae15bc35282c503aa51942b885d9067e1c04231800106b221b4a1141ab820a00041ac81ab0b8605a452c8c528b87173c38341ab8356041400083590c1e1a942b785fd0ae215d40b48a5704ae0f5c62482c91352223452c93e511721c7c3358319078506ae0828011189904162aa85510336059c08284f90d4a06ac4ee8343058a26d4a32938718661504382833d16b61c7c447817f1b8906ae6218c450a5a000401d83590c1e1a942b785fd0aea1a4461882570b8631e416281d5035615043818b5128ca26ac8da888f08c6144c45a4c798bfa18142e1867d0c1e095c0008359189230cc5ad85410676223c0bf9422820b0004352856f0ae215d40b8810528ae4be416487050686)) (q (ReplayFast.packedGroup 6 0x19442d385ad101e211442187e9227e1b4445888b707c622b2407d64125de0cbc48046d18da253341a088eb00262392290c5011382148428c89c925b625ea405c88909822592403d1450a5513d61e8816309e91e8636284928c8b1b04322473598fe05ca34fce7502fa05e472f46018d624e849fc44d38c021c1426946018c022f0c0a094c125c9180697294c10d3e194403d8735083e108430080968e6b4b9433a85918d3e1a4c972955b10aa0f1c319873489a74b948a2820b0d921944ac2920b09a64b8c223841f0f421804b2782050d261642402c5af02191ff6262850324121f3c8b1870f0fb2487c98b42c78afa0b1a3f1c53317c11f7e352883a8fa74cac37144f7878e13da397c0030e5e0fd23e6d017202614c47be472b8c6e08941ff45db809e01545968811088113de31b83fe88e316b4ab343df85d6140c5ea4353919a0e24aff8466857f1aec59e42298a0e0afa0d5c31713e902864688229140e06ac58882c3163e0d4c0508b350a26486c2ed435396aa1c0c0508b35002e141c38080ff065b187415a4229845203fc0508b350e0a1c0400b8b550c5614145418b010d7a0cb496342298caa08a438383530fa620ec4be435381422cd40d58b11066652642328b2a84531c0c5aa80a1166a144c2b285da8357028459a81ab2c722d520d5c0a1166a1c0c380801701fe141c30e8a83057e4472050c0a1002e45c4050801709f211c405080170e0a03fc1148b1f240e06ac41842298142005c9cf8b2b02ae45c45888515065243dc1a98a06814313dc58f920710624254050852704522d52050c4f7163e02845aa920710624254114d4bb1601028627b8b1f0c5214b436d80a111a2481c41c913310021cac595870101fe2a0c218864125920f4432983df04e20ffc0a885850452281a395d207106e1c3c0828b0089ef14b427d84f70e0e49345958a290a161cac2eb90888e5714b427b85270e0d13de38084fb21762d5429688d11656189c0c68c2a88e342ec59543538142234427b83cb0f9a586405a835308e21caca9b8229038a1ff23e6c3cb2b2a4f222edc5db1601173e2e785628d0304d406885968a87256c4dc8542895707fc101865e836b06d43404433886612ac8fb42b782be15f207ac0f5023e52c415b47bb8c9a500215cc2b927c5127e0d2923e856f127c15b444d877211323d8c4c9139d1d962b9862d297d1d8681f82ab1ded18d629a903e8b1314cc298903885870b0c8b4833d27b90b0e05a8637029e089c9948773058631f40a9803306ca0ff42c486930ec116261b2863707fa089c36e8589077243a431a4761881a0f223adc21b04e22a3a3a9c6410b6a28dcb2347358ca245141ff91411bd90aee441830f05751c9e0ba81831ef1181608b8604886710cc8d945af8b6a16bc5f4427784ee0c6418a8a228e3f0edc99e470d8c96158a11ec62b242e1d6c11e46f180a2478a370c43302450f7e1eb835929360f7c1de8429113a107a0ddc1bb180a19e638181b883772da435e8ad71762055cae98bf882b714341948315060e056c41890b483732da4556832b0372301456b86bd17622fec6028157252a2fe20dccb69155a0cac33c8b150e02300460182ef2a022ffc0dc81ba8cf31b8460286790e02300233ccc030dc230145fd887d0de20ccc33c46f18c3a1b7c418916317ba2ffc3b585010a4e42445fc46e198062fec556823310861c44198850d24ce1aa48498bfd0b5a4a9c51846a98d624bbc98291cc8d4b1f4ca0646a3968e3eca34bc69708fa2b942de8ae68d2f2b8456e8ade845308a45d9405b93a2016a0acc31702b11a1e319959a860b1a1c182469183be30a2343c5130a2a30da340c881109119e658d8bb08cd71a7441e80328c971c142e74279866209e230bc62b0c5228ca306ca89038e2ada2fbc5b115dd174e1c7925d236e1084300807b012d173e38185d309f213f42fb85cf181a481c418909501fe1ac43d78acc8b9f17dc2e9854109f213f44be8831212a157c41b87e910722004419861d171e2dac5bc8b3927f22e2418e8b5d0b9e2e2a2fbc5d309f22b2c2e984f909fa304490388370fd21ecc41c84bb18e6150463a8b3918d22e442fb8c3b0c1a173c637460dac8e2b422fbc4c32aa2543442c810305da15f459b45d38ba613f42fb845f0a26574c93686bd16e9160628985808ba718342aa854109fa117ca848945185a2efc617861d12fa007441c8837106220048b1835b2a06119461483bd24ba30122e7d2e50ba6173a306c4fd2a1230b46178b7712fa20dc3f4870f1072117c52d8c050c1a2c84a6692970c1f16b49728c288c1b200430e89450546217c1ad8a3d157230a410d8271065619443648a8e8c0b1adc60345f78a2649e200ec28f062a1b8400e88310bee4aaa2fec5132245173e364838f274e57c4972914524aa46dc34980292ab6081441745c38b5a16d43b045b7964e287a2d9cbbd09862ec22d8caab038e2a622d2d5d9101500060008bf2895b0004256459b80022fba24ec0010939165600089928b1700045d5457b80022e62048c001012100b6000802c8af3000452e41bf800206fa161c001058515d600086868ae7000440f42e780020b9a2b8c0010de115be00089e88aa700043d844b98002450a259c00121f91236000934088c700042bd41018002040220ac00108290ade00082b68867) (q (ReplayFast.packedGroup 6 0x2aa42388a9d09861ad44be93bb106e16f43d987e90d0e2a8a168caa908e22a7426192070f6a20dc1688aa28ba71c0c5558471153a14543818aab0e0a2a9c31f861d14ee2aa4b2093f710860c6438889e3240e4c7c54d4471890e2aa431a8aa70c3a192c55086df00ae20dc3f485d315561ac423891cc8ba72aa431a8aa70c96015c08685918c9e1b643648529071e134cb2791b70b22174a325c635154e125c3818aaa8c6b18d43828aa08c6b18d43808aaa8c6b2aa43588635234e2a7a31ac6350c87210c38892071536499c8498aa313c60dce14183728c6b1afc91a810c892f157c54340af815e0972055c2252a4d00ae3288496804f00ac01380ab04b9178e42a845686c70d8c05045db8ec241522eac52b095e4b4a036c06d1f1e3e342978f92808314b402045cf8c161be418940058652001210ec317043a08f22e6c7050a810ade1a282b685e70bcc16145c78a3a134e1c784d2819b2d047c380cd1c39169e1d183a720f1165e30586030ab3037404b4555828211422a0c5410aaa15642a885888b27135422b401f803e1cba2c4c01f0b9d158600f870c8587007c1614553803e19aa290c01f0c9513a600f8c12828f007c0a344e5803e26fa25cc01f1855129e00f84a68957007c2ea402f803e00ba244c01f2b5d024e00f809288a7007c229402d803e00b223cc01f29fd11ce00f8a2a837f007c0df41a1803e0682223c01f088d001e00f800681e7007c0794451803e17320edc01f03b5079e00f81e68883007c3994439803e1142179c01f05e5106e00f855286e7007c1b943e3803e19fa1bec01f0f510da600f879c866f007c3c0430b803e1e1a17fc01f0f050b4e00f87728577007c3b742a5803e1d2a144c01f0e590a0600f872084bb007c38c4243803e1c5a0f0c01f0e29077600f870a8373007c14041a3803e1b520b6c01f0d59057600f869c8067007c0194087803e021a063c01f0cc502f62e3902080e301c44cf8be680e3266c782406f8b8e4092036c5890c6a40ea035c06b20d214d4832406b8a620c2a02ad06316fe3e9a029c52d281a13941e081b880a3187436f88370fd220e440084bb0ad218f42da8b9b17ba1acca8d956b009e12ac32e8139077a52ac2fc875104ba068c0f0404f8c7a16d412193b30cb90096310875a80473e1c3f18f80804305e4739401f8042066c00f804f00a215542a58990804300844b98025003e10ac011850100a606244b24053804a1aec0118501004225cc405801f085605b432381891131008e0108973101601b400f8337004a013c028850d03aa3d8c75b833f030241a2010c01f0512015402880210f7e12d2010c0250dce007c21580530a0200840c6819b004601ac25f8523100e1f2c037853b0fb242548c387fb127101ae02980250dce00840cd805500a211e4063806b00460634280801f08561f2c037853b0fb242540ee406f926a2c944cb406b946a201a011c021033602f2010c51d017a007c222851d003e101c22080210046148c0ae86dd14ae01b4035804f00a201bc03882bb0b290a262ad854b0de105b685f86e8804b007c0278051004a152c2aa85611321009600f8025088a02f2012c16d009e00944ef89a7003e01b4220894b16860f444c787fd12d61c7c378416d804a277c28089a7003e10ac05e87cb1296481c418883b22c61c4c29b84c512d6148c8b9898e817b1c1c012c05500460084027802508ce0572012c703017a008c01287010666176ca4c81570de611cc23140bd8e021e1400f842b00da01ac029805100de01c422c85db0ca6140437d84b905120bfc1a4818d017a2404464886f06320b4a05ec61d017a265c477888b0ea6005a05ec53b008b135c3ed401f803e2cb402a804f00a20a940b680ff008a1bec37b8017017a261c294842312ca0f1c4a1843106d206342a140bd80aa013c2334045965a007c152816d01fe011430e8501017a0ad44c740bd89d602f2022c01f02da2cb415280ff0a02014c1be8045100e15940ee437d8a020df42b2843905290df605e835182ae13fa152c01f165a05b438386f70a02015402785270a52108c1e382a512fa20ec3898351126a25bc902895086a31e141a88939169a19e21a8c431105243344ac42a5927e260c902895c82db007c3808055009e02f448a92d2818f0154028869b17d5011627d80bc803f2cb41a883e30a02461c42287e9108e200425d86b90b2615342a3852d00a60114027805100de01c41be86550c3a178428c851d08362cecabb956b0b6a546c5f886cf018e05b41cc8885109a165c00f416d8fd21ae42da86cf2ad6190c40e8489059e0a94247816d1e21106e8c388432426261a1becb2d06a20f8c280918706fa14744ae87cb22ea24ba1becb2d06a20f8c321837d08361464382898286fb2cb428c8b2d06a20f8c280837d077a461c4218055009e4b4c909898286fb2cb41a883e30a02461c421913f0d7215a41be84e912650df63e5931f10de0df444a43e38e062cb41f1851d12d50f8e1a889df0e0a275c2da8dbe86a31c14596850100aa013c290878506a2146428e88a1131e25ac902894a86a32cb41f186b106a10f8e2808055009e03fc28c88a1130e004c4a14351965a140402a8053009e01bc03883e31186228432885a70bc6108c407861510860d4438892a50dbd0f8e280805500a6013c28c851d1142) (ReplayFast.packedGroup 6 0x25a092c0ef0fa1047e36d812682370f5c029402b806200aa08cc3990b4d03d6309859681db4b948a2820b071e134c328842903ca1b248db807b28dd03a6274850e81cf1adc25e40e582a600ca071c0e306320c5450540e383562bc206fca85063227ca06cc32f06422c4a065c3210656016202fc9a300bd03268228f4503023a7a053c86d16050266198832b175d01a6474886880cb06140c38e5a80c302d40ce84030cae0ec40dc405f9ffa268c7a782d72065013632a8854809701341cc868080930fac1d880e30f761d94a00400d9b5a003402f81631a5500360068037006a0184678400d801a34240258d2b02f236bc6d684eb00d236a429f81771b3601946d2856b0ad21bec2958419090e368c1cb837f0f4a0122032c04b1a5600340328d088097012c6cf80691b5205241d980990a92137a04cc00d1a1236bc0c193cf19a501a604c8da507460034684806919e2029c0bc8dae814f00dc0068d0902ea012466987a5014e10646d140a78ad615a4247837a8097012c04ccd2b02c636b2025c04b00be3692025c56b0ace012c1ce835f07ba32c40b48dac811b1ffc3ab406982ce36b2030ccb102e236b202fc00d1a1205d40bc811b19a5012e0258d2b00be0e741ca8da500c2368a032c17519a501860068d0902ea046202fc04b1a561e3c01d8049801a342402480f502ea334ca4e8d7101a201a40f9820103f235746da849f1a91012e0258da908f6057c678404b8f2e1d5402587950e4a1e3c3c9803b001a342402480f50ada15ac02f8da500c2030407280d901be01a46b88cd3196204940ff81f9014e02246ae8d851a9208c404c82b901de33c2030c05f1b4a05243cb875500961e4c3cd803b0ad615a41bc878f0f2e0034684804901ea15a42b383ad05b607bc03480c901aa334c6b889d513020a241068db51aba36140cf8d4880bf05241db9486809700346848569073e0e741d083951b5236946da8da30292039c22681470e7635746c28ac91a910036046934919e2003423d8d9e801b4d24678803700be35c40308da501aa03d44ec922b28e245646958d851b52121c29a81ff074601943e387c50e9a1f5c006871d037a0e6c6d1804b1a9236d46ae81a528c10186030808da8e236a2030c05f1ae20ec44ec80610196477c09f8d8503fe34ac06880f501d2334c0768da3009a0234245811b882236ba076c11901d3017c6b883b113b2018406591df027e36140ff8d2b01a203d402380f90246121c0468da30816081a046c56b0ad20e6404640cb806e00d46788cb10276038c04340618102477a02fc0ed076201846c2805f1a5604f43bf828103de08346da8d49019636a41cd87f90e8e06f49a48cf08197032ca45405f80be03a48fb8da881d303b40c680e91b5904662078cd281d312fc1f385210231017e07680611b0a0ec40658da900be14b46d683e70231032e07481410aaa0a044c081ef041a36d46ae812f1a910186109847080bf03b4243818d00be01941d38db50502046c0304065897e03d403285211b5901860768c9f0732368c398834f081a36bc9b2817d0966334a02fc4bf01da0ec409b848701ea1f1c3e091ab0e9a1f5c3cd8741073636d402f80610325017e678818d01da15ac2b4811f06f6017c0658da3037a32c41a789411a9104de24380e901ea04ec2448281010e26046c28db503de08346ae8d49025e36a436683a706720e6a076c1a301da45642438d2b1b4a36a429a83a301a6047e6d48d2b01ea36b429087c300c903b60d18d2b068636146d28141076603b46da89d519a6136c252820681db050406980f50ada15ac10183a503ce35241068087114603846698cb1008e00d49b38089026e0264076811e83cf080c01c813723ed068e1a18d85042a36a41d981e7034607dc6da82d5041a35746a491f7025f00e42b48567025e04dc0cf87a2842b039409e83431b0a369407a83a3075226040438d5d03de0854106804b1b6a35241cd80390ffe1f5c03482b3019232c4a278cd287530e8c09e856b0ad20ed41d48db51b460e6ca5487f688e30ec4074803c837b15b42b382ad03790e6e2b485670d9a080c1d385ca86f30de46d1420782fa36ba0fbc207034504de2548da3009a03d4097839b1fc504be2b58569090e12a46d1839b06f504960f981f71ae2079c6da40f588e234ac0948d09025e33c409a8d85026e36a40928c9f01e911c61a28d85026204ac67893491a110f7e8238f4103063a721bbc1c716050dce4b985070a160dda175c3df17910b461758bd4824f11a40aa801e82070404b02405980b20dcc54d405980b22a840938103000611c454e8aa9098a0b449038aa70f9220ea1b9c3730206000c31a891a86e7049c081800308e22a7455480591542131435a887f10f62aac24b8aa706e61ba42f282d10e7206246dd85ee86e7125c5538059154211c454e8ab50c862a7a093c059154211c42858a9c820729dc2388a9d1552016455084c502062a8c1b9926682072aa402c8aa102062a7c53b8471153a13140938373906e1fa442c8a86824f481c85b897d1536278c1b98aa6820729dc2388a9d155201645508503024e2a1a02cc5d3000611c454e8aa909861c14553864b1536481c3da805917ba20dc55185ad021a1ecc3f4959b255a5544a8685fb06b2040c176858f09b20b12325c705154e174c00186358c3a))))) (q (q (q (ReplayFast.packedGroup 6 0xd7a11bc0bd143a002c509820f142e1ae411b435f866e25f450c434b866e20cc50c433780161c1450940bd80161c0c509400b86960cdc005835f143242ec05e8a108017002c27d8a1106be02f450c435f8e020d2a005c52d141a13fc1a583370a4a11a43639499063a055c505800b13ea000c08f83890add0d2e50e834b141e0d7c508836314160ca41bc84fb141a18a48a586bf142d0de61af8a11069642ec507436386be055c508435f943a574c3588a1a86970d2c50e85090d76215c42d84c10c4e494c16585370e1e455c0bb86ed026e286a1a5c39114390cde507870114320cdc50887df12f90cde50787011432142c514897d098220ec29387132112430427d8431141902f630e9121017a287450d86b1046f1ebc4f040bd93c21c0c5098229017a0ccc50540bd92fa20eca4c86a5141d01be03780bd1c4e08d470f40bd847608e47e3406f9faa402c11b8e328047008c037853101790bf632984f685f7142c2838c38845308a4418897c85eb086c3ac83d904810b8e9728b70857b222466e4147857a3c0473781811f15051631f85a50cb900a628a8513028d004e014801304120514239424984921db216ecbaf14e64fac5fb4013810e082400942d78b5a16f4953800485ab065c31b80b5066e02ac23c426384c62f6a15ec85302ea0af2164c55d06d10afe0a5894c8537058c1ea42338a6a14cc32d908c80df01bc7c34211865e0ca45ab41c1802e44a4420848280a32d64607401385360702002c013000a08445d14005800a1c045cf4013972600145cf80130dfe2e8a002c0051746014451482330caa164402884bf24ae2e82028ca9100a200145d186fb0c3a08cc5c994990a4e2df45c487df0dbd01460028ba3174208cc5c988f111ea0afc283850b17122df435f865300a22e7215fcba104662e4c26482bf000a2e8c11986550b222e8432a82c8857f00145d18ba104662e4c32a8b7d098a0afc5af83330ed60b265ce85d90b6a423215fcba104662e4c5be84c50c3a23c447a83252b3a41a457d833d06760cfc07d902908ee40fc0ea827504e651cc21a95ff210108ce00287031745004e5d080130d62574c5c44013857e08cc00942bf8a2614545c488ed16f9004e0ab83c305ba2d7a002c211172600145c4851300262dbc22182f124be2df435c851d257e2e72002c63f0466055c1e1800516bd08ce0ab8b5f065208445c984f9263e42ec5b78b7d0c520afa108c23316be08440ab8b88842314143f0821084670b241198b6e8593219c5c484fb06521434b1a8b7d0d761bb442187112c2e0f0cadc8391085908ce9038831212a08461198a90841f14740eec38f0b8e57c425a936b0ac1072e215854f0a6614bc7674085810e1104108403b856e1c1433786750cf6199c380808505aa0a6415186dd0126083c2be805d0ab2523c102898503ba072c27f889707ce0fbc066803a83bb083c9e8870105aa1c1404280930cde199c27781dc841f1c0416a8705010a024c17e82fb08a60d42104c2fd05f6021a0e5c44b0a55049e95e82c8810b021417a82d50dba477c2ca8405080e12d2042c67b05320bd430182270456072c04282d705320bd40e58603044e08ac042822d00fa0bec02e855d024e00ca042c08507720ec495e82e283970bd4115822d03c218540e5814f0066082416b41cb85324d2c0af8619041e0b12093c0870396049c2c242f585fa0bd219cc6dd083608b401942f5821215f216ac3b705320b54162814b0592083c16bc44f010d0b560a2871e8427084c42742cb906e211485042b9830e061473242b3a0da060c75541d3a7ba074a157c9bb1fa20abc81742899dc23b741308e4e84b7082c82b42538a260d2a105cef905564102100c167012500ee05b81d51d3613cc144803b0d3d06ae0ff81f51fcd03960ce820b040215f40d5822701ca27144e381c301ee094cb16815f04b5094e04a95ff04a600cc60a841e851302dc0ea82f51165096e383854126922642129c0952bfe20f4019420b844e06acb16820b02be4d24aa7807b245e081c4c841a5966e2e441778c7481cb082c9a4814f044e58b45c3819d138a069416584370bb203940d5815f0e0e542c2c495ff016d069610581ab044e58b44e389c5033a1b7412d40e5844e58b44e28b87033a1b742d68253086e168c16581a50006118c080835501c9094e10581ab044e58b44e389c5170e067436e825303ee096e00181c90386118c080810902ce057c0a9803303c20d5425c825b0ab6107a12dc4b9088e1622129c1ab044e58b410587070546081c0a7819b2692542c2c495ff1321082e113962d041606ac10ac19b0e0d082e113962d035605cc103c5cd0e0d08061138b87033a27bc62d41ab938a0ccc0d541f786c62c220f7c9d9269205ca0f3d22f2bfe28542b041bd9c92244c723817904a506aeaf6926a8287050caa741a38c5e0ff20b6c1670e0a05140b683b3050a114414382db05060d1c26a86690ce210848c088c325a61614251849b0ae60f4c00f873480d701ac7d287751f51067e94f831a82e33d2475181751f4105267028e1102ea385a0a3cc3b112e1c141828c390c7e1ac40a385650dd5051e1978b78827f04fc2898515147d04fe52a8511149504f6365846282771b94418916304b504de42288430fd21c4490385ee825f1b142858492824f1114ada40978c9a) (ReplayFast.packedGroup 6 0x1b840a78a3914ca4bc405295ff019e049c15b85dc824f180c44384130b32470c0b2884a819f058c0b391c30bb9029630a860b08c6000c2118367293a4f3c03e82b1024e408a045c09b03be027c10d864104e21c0c00b8621216e0c64a688839107608f400687590ec620040db82f50bf2090440986610116033c05287250f3e2a9403995f3069a1a945c7411b8c421b7a04fc09b152e027c02c80bba9320a9c039409f952e0c8416f8a9681370c74199833d0e061be437d833f0dea005c04d8a9727d6016204dc271013e0c5c5b2897d1072026c3b1868e813f1f3407e91b3149d01d6381801680e72b0c0398bcb064a2e0ca6193eb00ea0282039c07302ae30e2039c073013e141c4a9807480e7027c0398a490586055c0dd8c3905f6481c885811a80e7073462b870101422e0c07f8a290666258c4af9159158642dc41c88010ec61d6418c861d04360cac320827110125344039881304d655e48218f410cc207c405d812d0b39073604f8b83161a073452482c30376143431492ae839b027c05090b710624254a5d409f802e1c0c62b809f1586191c1988157224630e204fc157005101d6524807501fe027c00b870318ae25f44189095158645445c1409f81fe187429686df107244cc1c6809f08560734625835d03764e048b48ac303622f2c2bf83592c3208a461c41cda5020734a00819c813f187436f883922660e541c88c4b054a4a040e681bb06b2027c0ce4391872206ec1aec35d0e9e0f840d895b2872302d48b39381003606c41c84395886206ec31b80b527020a94add81b118960e461ac857e871b03fc30e86df107220041378ac30c8244c433092c90b5a10ac0dd92a70c6e02d49ab8c4b2b7630e423e93ed071a146c628407594920e44524870118ae0a0c3188397189601d41ca80b50b5a06ec33e874f036252121cbc2a503762b0c0888b82872b01d41e280b503750e461ca839118950e5633a92a6872310ac933883922660e4422281ba87230d743a783e1036219921c6cc570a0a2c3492f437f9e52397470884e70111046693290d903a503562bb80d50232420a1bdcf851e5e05dc80d41df8e0625cc1bd81df0982077c28586c70de61bd483491591ec605dc0c08fb7279e3ada1bdc6c71451077e363869b03be0dec3818a6714810dee0ef86c50d8e1c0c5bd8017187e2af41958b970e0231020efc6c50d8e1a6c199926b0e02077c0058a49148a291c8bc89e483bf0ccc36286c70d360dec5c18c51214e2b0c2f9815703be0cac17d86f31ffd0dee31586c50d8e0dec0ab931518690dee38086c706f62a2c5c0864104e258821bdc70106661b14363869b214e17cc0ab837b158230dc19581df0a0e3ff41498ffe86f718ac36387ef262a2aea058c0b123fd060e5ab8183177e157c5de8bbb0722060c5df832f06f62edc311850d25cd0dee5de837b1776060c5df82110fd90dee3828bb506f6287c3158183177e1af419791d286f70dfc953839503062efc1bd810d0ba21fb45dd437f83062efc58282ef06fe2eec31f83950da60e341814395830608445df437f86fe0e463828bb4871b170c2d9437f960a0bbc2968183177e1af44918ad925190dee95388c700b1060e0c187031769060e5ab818303760d2c4ba4183977a25d4381861d0caa1b7c41c84bb00b21644086964716ad00860c1802086f3216406c43778d6e2d9a1b1c28d1ff50d7e1c688d4866f0eec0a58086824f1a9c18993dd018e180c08081671472049a15ac411003505ae833905b08f63bb206ac3a5074e25e2061cbad09d62e12051c3b902d5019e06a87ab0ed210fc033827c81130224061872301450a9e153834b02250a9e15382cd02ae2b4452d8511121d0a9e2af8aee82671954383412f825e1ad406c828f062a117409985e7103255f2099c12f0d6a036418a845d001a5832097c12f12e61c0c0994137975e0bc45c7413381b20a3c18a845d02662ebc35d86890d1504ce1f280d8825f036418a86e3106e1c3c0978105062a121c09986af161a2ebc09b86e3063a20c48b1940d2be62e3a09bc3150dc620c486590ab152d04ce18a86e3106e0a3c22e88190bea179c099412f81b20c54371883708ba130435a800d054d036605080d9066e1c0409b80a101b20cdc15a81c715fe2bd4097870315f104be261897d17ba20dc57e8653025d04de15a80a115e22c1c1af8b0f026e04541a5c97d106e1c3c08242b5856a028409b888915e21adc1b1834b161d0d8e30e85c327750ad605081371112071c15a8af706be2bfc5ee86bf15f90d7e050834b81b21c0419b42b5826e25cc05081c701b20cdc28382b50c3a1c0457f413781420364381833682271c0c4b940d98142044c57880d9059a2c1a06cc0a1022622a44528af10d621b9c06c95d315ee23b44b98889297614343f68189026e1ce2089c0a10d62208408983292ba62bdc4768af90a1a4b1c0c486290c5610ac579935713ed044e37380a1066e208457a832905e22bdc22e84c30d621454376884510861ecc38787e90e22125441a950d2c2e481c089820313ee2bcc9b4961906b2120219bc37716250abe1578a7c846f2c3489440bd9d3613cc0ea400b80160d7c05e834b1439002e0058a13046e110c5068337143202f450e88ed04b2284211bc3371432159405e8a1d046e0d2e1a58a0e846f08dc1afc8430e22)) (q (ReplayFast.packedGroup 6 0x53c0ed88e1055e017c0534001850e00f4317867b079a02fc38083470e0a19a41a18001078e4d1407484230baa12840b2814c800300f4317867b079a19a41a182830db6055c1e595a1000202440b282c7055e0362047c2c910c100f601e833d011e4f7433d8287245e19a4338814f0672030e1c484e4807b023c382803d0dce0d1c0ab81e4811f19ec3828973007a1b9c1418287067a0d1c047949d0186295c531816d036a2f7a061d49d0cf61c144b98283068e030c3cc816d08ad030e43584fe807b00f406186db0a020a1c326867b0ce2025c9f440c3807a140406141e589fe12e2061c70505060a1c1a3897309fe1e6433d86710bfe115c04b816c807b086c38280c3068e13fc19e8285050e527401e8882818719c414386db012e19a419e834701860ffc00084ef1029030e0aa81570ce20a0c33482870db615cc33b867b068625cc3808347064e08bc877847f172a00c4a9680c32a9205b40f2858d10ba268482c421b8e0a0cf41a38701097213fc33d8a57001e21aa106c97326a60c5c020403d844603e4326821b007a148c25793d110e61394461820c8447020c8ef421b8c9a03e401e93d110e61094435890302ba08369ee802c81bb45cc8cc81ba813f027c06e41f384aa088c28b82ad12fe05d474041e58e6a13ec531413d855604f426684c70fcd04f601b87b1236904a650489f5063627f435e878b252a524206ec9b30141036e106824881833c741308e5c806b05a4add84fe801f003c91780db0692019c04a945101ca0374060807b00fa01fc9ee821b070e04f40f2800b032638f47d4901d1ea23ffc09481f30069064e197832b13e504f644981cf0626182c30a841f019b053c054c0330aa601ae1c583550279019e0ef8b72801f0e1ca28821b2bfe527491780cd069201fc03d8229001e3d4471e8fa9203a04a411c803503e607e47ff82051fb900d601a90651f5201ac0c991b50e7e1d0c8d28067085e02a2035d0650a5a01ac00895cf0caa302482e400f819606d4380876b181648948638a9502ee384c791800f1e6108a67a3904702ee3e72110c09501f24f742a9915884370e1c0044215853a1b7a103c1f503fe3f92100ca21062a27ea052c0a51e4506860ab8896832f22ec81b40f792c21044494408d8e0a03fc30e819b040e07ec5fb8aef011a29cc0d08c2f1d7e03dcace80a1032e0b540e4806083431c1407f81fb011a29cc577864117ee088430e83d7240e20e44008201014206845a2821518e9068657786410c3a159c2b48c95193606848d792a725021a6c305893d293616aa10ac8ed00e61174903883703f62fdc5138bae84031c1407f81fb15de13845fb41fb8e0a03fc0ab8c75004a29cc17985ba83e3117486741e382be0802076c52d2c9e0e3c26980ed08da12d408e8915078e4a0c2f141cd87d651f439b41c185663d3a0dbc59f1e0e17120d9c455016611e209bc57902e5049e213899c815f18dc93080af0065013e359804e82370fa490340cf8a4e194c0ef915480a7022c137916912fa20c48b18157019e2adc5ba8c0f06561fb461787030666005c283949900a5033e045897d1062055c8b18837235a053c067870303be0ccc533801727ba0a2c0a980330176463ca4c802b00e631b43398b8e817702ec54b40cf8132033c54b87ed15dd033e0458655013209bc06780a112fa20e4418909502ae458c40091330c3a053c11386dd0c8209cc13a811b0a5a066c1038127090e1474072945102ca264491591b314da0abc2b0824f040a10ac2b887f505121974ab881fb0556389481e412780e608dc2328c748237005c0e081af0235033e0459265063a09bc93d80cf0a02049c096c63f0aca1bba067c0e502ca033c2be4127a2d2055c617811ba4f231d207ec26105d1033e14c803e814b0984733408b804a27c4320808b157e029451680cf14e60cc42fe40cf8e060ccc00580170696526403940a58452005c12b870314e5022e01289f102ae002c5168a2512f90096012808b04e22bbc2af8a96811b00944e1862115de2ebc5fb83170522297a045c0250caa081c32a808b011a02940678343293a027c11888ab0d42220a069cf6f1e2e05d474140cf811a009404c901a814b009432a8214811b0cfc19e8025066a022c19d808d269215f404fc319014102367c2951d0676009432a8707066a152c2a38477011a408479581751d22106428e84b100e5023601286550e0e151c81380250caa1c1c29680d303261d048d5808b0132134404681171e4a064c3a0877906320a9c44882f903b21d72046c157026d022e01280990462195404f808d0e0e152c2a3854d06760cf429690112026401c07e8f7d01a604e40c987410ef246ac268848702463c9c08b8baf152e022c17b409f8caa402c4558347293a026e8ef845a813309b404c8aee811b0cfc19e8f7d149e405c1c3817d1d19022e10d864104e2188485b94d1107208f49cc8763100206cc0db86b904d2204c3308aa5011a078a012c09b0e06005c04f8025011602943e995f304522e3a052c3170049022e0128317004a027c04d8703002e022c18f82de81171b1c03983250a1608a45c78527208d009604d80252932022a012c09f16ca046c41c86530ec6032c1a6810d0d8a0092045ca29013e09c404d8703002e1b64118865503be4f7404580a100060a64189846302ae) (q (ReplayFast.packedGroup 6 0x94432e4031800e055c5689509157100ae5778adb0a0e2b4435f805715d100a600380290056055c568402b8a2600aa014c157005100ae2888ac4802300444189095005600c4a848034806300540038030806b001c0158aaf2baa2ae2018cad104f24fe2015cacf2a122ada008c97d0029001e0ef833316e6140400885ad06661c0c00381df002a57cca4c80bb006200d44b985ad0056005201ac33303be5264af980110e061b74001846306260adc0808a3914ca180c0518035048900c6199915914521c0c029802b056e13fc21d803080a72b1c55e9205156100ae4be88370fd208fc54594cd14f1004619993dd029e05740a980330e06077c5b9802b002252648ac8a292be6194c00386dd12e610ec7dc86970062449c0b484ff06d218cc56a836507fe1a4c1ab840b003500c67da8f6102ee419a008c333068a0d1ca4c915927ba28a438180070056057c0b181ed03d625cc21d805f207a3d8482981251de9001e00883430666077c003800308c60a640ab927b018e0c4c02e855d14ca221c51c860327b2018a003c33300224f744708343068e1c0c018800700a6053ca4e8351058622ac44394b9023a52dcaa9805b03ee051c12a81f305561df202dc90711f1014e00380110666054c9ee8703029e0d440b4803305860b4c3198365115652e41fe82810b19001e01880110666054c9ee88e106860d1c180817328a2036c0a78033000e1e6415782670462299c13f824d06361a543c6874900a623dc5e794f880a723840299457296e0e0ca644053aaa607dc77d8fdf26064012003c0110666054c9ee83470062053c1a181730e0625cc470826f002a190416182d31156221c08e84df09ba554c003805308560fc432990c90c36198426b880c80a724dc1f18052800f001c0e6893700a7017c4d7403180224d241998347293a059c441401180220ccc0cc922f27ba058c07f802b829e4f740a9803303be00aa008c333020a004400a803104e21c0c0ef830100a6054c0ab814f27ba0d2403380330a5200ac51481ed04c6016c060810b0546118c93d831b14724bc44b9800b0f1a05c49a981170f22168482f410b802a2ee4806922511f2196c2da854308b20b0c0058a45069622f202dc05b02ee05ec12f8e548023077c5b9841128a2005401882710e06077c36e8349245e046403f836b0016000c2318157018e0c4c008832b020228e44b98603006a2f7a018c333022200c42ee8105a4560d22018c1570e060444a2881df16e600c40a7922f00f6042c091949902a61b749ee8a63214e00cc15a8a3906ca0412091c4170832053c0a986dd0d4e0a7c188803302e6298c17383f306ad04469e789d902c63a4c7978181203504161ed83f481ff07b403b40318e06077c00184630532055c2e783330626090c37e814f22b2180c51c82b70bba104401a837a802700c400940fda4ca074a010c185004103b6235835e81d31b6417e40298dce00a206bc217066d012e395830a803b1c449508816802b0074296870701fe005407480d70d8e012c00e852d111203b42348525293242ec1a9833b085a047c9e4816702d22c3c0c185db05de49f4aa49343032d03b60258bd5003a14b444480e924261f6c29b8825233649e4025891d124210b435b85ee81d3012c00e8507002a0b4206bc04b003a035c00a82ea81af012c216801d0a5a222435b81c7124224745e48105022e1ee438787b725da1c443ee8823031e064437190930a6e543411f885911ce033e3c6831a809710b400e852d11120ccca4c84d500ce0a4c833832b1582007429688890666526426a80670526419c1958501019e04143dc921315990076216804b0226035c00e40a7865211d2025c0a7022600740258c37060a117c93680fe8097055c089842d003a029c0258bc901af0b3407f404b885a071c07f401d803a03b40748c73014e0c1462a845d12e6066c07d89d315da10b419586c3022e11947a78f0d0f9e1f5419e91ad0e1e1cf4797863b0932062c02580fc803b03a46398b53003a2fd407680a7060a315422e8973085a1b0c08b828d1be2035c2f690b714e20bcc0a78c2d024618a41e08d192a0d03b62a0897281d3055c4f5401d803a0c5414785eb0bd20c243c49502814f03b407480a708be25cc0cd842d02264accae98b5306820444290856102da4d240f7922b104e40d41f58c2c82db12d40a6c40f1321044608980a7085a4accae98b5301fe12fc42c915b104903b6053845f12e6066c216811300064accae989eb0dba0a642a0882701da30b2074c51d12e5029e4b9819b11da10b40898c73065e029c36e80e900060a6407f8acd1616210c3889207181a13f4076c51d072612748b540e9814e25cc476811318e610b407480fe81cf003407340e996660a3435e832f0e8a1a140738a51058630340888acc814f25cc476811304c9023e9f7856280ab14a4076403d8a9e072c77785311d990006000816700aa1b74334803d0c5e0cf49ee82d307fe08b40008287245e19ec0b4814f034600cc1a792d280ab00f400084fb0e0a25cc334867b0e0218bca4e8055005a18442ea85fe80ab00f400084fb068e0a141a1867b0cd21c14a4e862f050e477448a8423006a12840a6893a80030a14141803d0cee18bc33d83cd06860a1c05f870512e60d1c000845702da023c0b9833d00aa1c04a3881b527ba) (ReplayFast.packedGroup 6 0x1a40a3823d0a8e016c05086cd01c901c6a4e819b00c606dc00893dd0052034c018802b02ae07ac04d88e10602052411d800b0686152c2a3847700ea01c4062812880eb034c09a82a9028d00ae2e68011033600ac01091df269251c403d8561005e07bc38483eb02d500ae01880952bfe02fc9ee836b0626182c06680ea8053073ca5c834880230c740148011006201d4a28922f2bfe527403e834901fa00ac315813300620c748068099062609042d68dbb05da004444486d680eb00a418e807523be48ac1a4802f03d6000203ac031063a4f740148011026200bc015831904d60c4c0ab80cf045a053c18e83130c160044018803307121394099803a80530c7401889d9056e054c1358b61005e058c0158319019100460cd806300220c7401485612bfe008401781b680530c74008947100ea0d2418e8011004201d4031813f27ba003c9f2817f030a00a477e825f136104fe031831d032600440188345068600bc09f922b004104fe18e80b1001e57fc0bf8185005219440ee82211dfe09c409f419383360c74017806300220d240db8074802300bc2a5806304a2066c018802b032609ac18c802f063a004409881b7a456477c0f583488327066c03182510a96004418e8883095a03ea0c5c6150c06053c9b183f9036605941b082090af90046018809902ae00bc18e9451245e0e1ca4e836b06264d8c029801104e20dea044c1f9011101465e382f100a102c61e889cb22b2066c058851907a2272c0f3802081631c0c0ab833480eb527401040259e9605e47d1401780ea005c30e80070a5a02c45eb8507004a01641278a2d021a2d9436086df08be484c41b8df10fe21ecc94b828b23b2028486a85ae816302c40c3c507065902c629680170c3a0094567824f14a6567463680a1171e132c2d681cd2b15005e381801705f60cb40398703002e0d2c5c74021804202c20bec87920d103d60ea820d14fd03ce358837681d7182c30a80f5083d00860c3802081cb0a5c46c4021804239740be8f0481ab13ac04940cf912e14ac058c267114d00fe01184eb204500be05880f3044e0c4c19e81b7040a07240e191690532053c1ba803102a6055c40182a3060208c4099803f067e14b4017810902ca271407285470a9603dc23b80eb017e01fc11f841906de03544c58995019d03ae4e3803301d6021c1c08422819f23cc1238999019e2732079c299044e08dc0b2803f0af902c601881c503f6089c11c82c309fe062c4b9850d03f6076c10286dd044e02c40858097046e00040a78111045e064c07983cf037e05840b2934d043607941ed914504462644a38843c8447025c000824d04ae090c20488af0496177c0ba853504463d820c5c18b03f60714903883910621fac8b18253044e076c0d880010216053c36e8973045e064c9a6918f25e631a2129c22703f608e20c5c18b038b07ec031418b858607ec5908c2f02ae304460d81db16ee1adc14682ef038a1dc43dc882511ba53340dd85ad16ee2ae4102832b03161a4417241c58586089c0ed810b029e1b743889267184607140c941fb82ae0b0c134800704a607ec12c8c11034a481c0038b91106e46b43f494cd2ad616b46378ad1065618144ed4259858609a4003825303f654244be883710621fa48b1846516ee06ec17794cd2ad6183a0fdc00703f604ca129c61d04b2094c0ab832f04da2e3a129c15712fa1fb44188253171d09b6289916c84b309b4139815704b209e2139c26d22ea4fe2136c2c311b615949fc42698142001c161815704d22c842c08b1684d3001c134826b90da2c0c1958a8484d3001c903883122c642549fc9515166d099e20e8ba684cb28a485d8a290a52001c1328991000e0254a28953c84cb4d2407c9604826b116c098ca6104c904ae09a812b02623c3c9a48ed28383070415c8ebb03023d9a032c3df00ca3d1c0c08ea084cb4f04781426387da01320c3c02102fe061c72941d98d6e18743208839106e1d8c40087e91012197c33081d9024e3e12045c5f70116251c13881c70015045e08b92a684c310a4aff841e84af10042954255816a04da05dc2ef00c6248a02ac0bb088604ca014c6550051004632a8010800f195400340158caa0152000c001002902c60588014807700ec00a4097812e0052128c6550a81093e32a8590849b166c00a424989560052122c9ff0029090e3048014848326b400a423f8caa25b211ec65509e108e62c58014846f47fc00a422f8af6005210dcbd30029085e229801483ef2ca400a41f5964600520f9c65509c507ae32a88aa83bf195444340f381e600520edd4110029074e32a82b0839b195423e41cb8caa0efa0d1c5830029065e94380148327106c00a418baa5a00520bdca59002905c632a90a482db123400a415d8caa5102091c6552139047640d8014823319542f041178ba20052088c64d0029042e3188014820b18bc00a40ff8c5a005206dc65508b1031e22780148183112400a40bb888a0052051c7010029019e32a85d880c71c1400a405d8caa18e202bc67d0029014e0298a5513ce0a845194053aa12095c51e4035804a28eca848a5280631c04003402b8326002a014c0150052144c2af8157151900a60038029002a00ac2968aef0c3a227c44d897d107220dc40087e900620f5c62c8ae90c7a2f745cd85b52a3655ac26684cf03ea)))) (q (q (ReplayFast.packedGroup 6 0x1c06c404f8ca6187404486df106e20c441d87b322c61c4c003804f0e06037402780410a6e0af4215835900b90226003804f178213144be8bdd106e1e84086404f8a16141c5e040158226001c03e804f016a00c4218861f002a005c36f88291062458c047404f802e024430e807d011227144e386df107212ec400861d000e14a4027810d062a0362048c0150225023e086918f062a2cc2044c33d293101f6003808f0112001c04882770a4a11a49e4807c8123001c04f861d0a5a0224003807d12fa20e441884bb1002458c8658653078e14a4127804f01c64a240864089800e023c003807f0696038a03ec00700fa09dc044808f8e061dea044c079006101f60588007013e1dec03e88370fd2132404f837901c501fe1008319062e2c1a03ed207006101d629586fb00ea0394444801680eb13542ad85510a8e253c50a922f011e2642033c1712502019a038c63704a901be320861d04e22f441d7405d816a006c074405b82761b8a028c1d706c500c6018805b0e0601440c1405b8062060c02d805180a224c202dc03100b6028c0c3897280b7016c0c180a316d6071c00b405b92e6007c051897d10761c4c8ce81bb0c3a00d40c180d92b3a183201ac6c706a6047a018c05b00a200c401a80291836018c018805118360cf45bb89451292004402e802f147a1734617806b84e21874034c1d90dbd016e028805b0062147a02dc05b00a200c40178a3c80bb01440188ab880b7141c4a9405180a200bc02881570022016c03189730a1a21945b5861722c1016e02880110c7e04b428685fd00b61fb45b5405b816225ca028c0510306016c32488210141016e028818315e6016c0ad8b6c80b7087c0588b6a80a3016c0288b6d030601742db83170aae485a02ec05b16ea1ac40c1805d10464254b138a8880bb016c5ba86b100a22db495d805b254e00145ba86b103062a242df962680a3018c0c1805d0b6e0c5c2e6805080bb187402d8b750d62237c47182a305ae084418181450a8a172430040518c3a18fc02d8b750d62066c373939909221aac18e8501107220dc05888010fd201445ae8c17037616b4171405b83060c8c35e805b0aca44a202dc0630306208419186bd08c21fb44b98a3b0a1a4b1c16586230fe6308408b92a7156e4ae4613405784ca04ca012c16f0049014e000805680930cec010402387ee024200fc42b003e58d429393c90d3213ec01f401f8146001c293842b0092259c0b380230d8a1b6c0aa83d1259e0e2c00f86bf14521dac4b980d90862014c19d887d0bb50126011842b0091014e218850b0375012635f86c509da00fe2938973201e164a011c0230146149c215865327d20f44967837109ea00fca4e80490856149c32993e90d1a01a493e922e807f259c05185270856194c9f4816902a20f440aa8053259e1b6c02d949d007e0e142a981a9035a067420a805d2a1e01ac94c811880d7149c215865327d2016c34d8069870e4c6a01fc42b0a4e194c9f4949d07a213d4967837112e6028c514803e80b7028c0038527085613d42ba8a2912e603642188b85062a060a029c0a30a4e10ac1e892cf06e2008c27a896702ce014c34d86c7058a25cc5148343007d014e05185270856194c9f4802307a2055427a92cf29360dc436d801f293a1614024ca2912e600fe2158431007e06ec32d86590a16130422e87bd06962dc2011c42b0a4e028c1e892cf0d3211a423795f3145252bc19e89730862403c0dd887d0046142c1198fb6808f4d541fd40398072011c0b48ef8808f00a401c833d008e05a48154047805200d419d803928a20124029812b002200c41808157008e016c0688129046a181c102806902ea1f947454069814a3c8c53d80df14ea0b3c16c85f080b73c3c73e87e501de1c9c0cf93e310e1011e01c8169005200d419d945100a651c47dd81ff006a04ac0689089027a011c75d405382d24102024c169041500e601a802902e617340ab830f00621b74099816d09fd00d619f8029805600c40148133000100a60158031006a014c0148313269600ec305822b045a37b41a4922b0072055c0a780cf018600ca01cc14f062608b405f807f069200ec120822b0c164d2c14c8003002200c401980390bbe012405480ea80931b7420c81570a56095c0f083c906a22f7c4b940398c2a182c8a2838b057e03ac06a90f2805300a41b5922e805300d4029802f0056004401886dd27ba0d24014922b01a600842ee8135007207e411a800b02a6055c0a780cf022200cc3d683890b0a139402490db01ee05241bf805b04fa02240878767269e3a92029d3cf27ba054c0a7815f02c6055c1a289d9006a00ac00880310382044429587ad03da3bb48198207208a017c0928f4e806b00c4099802b802200c42e6802b02a6055c0a7819b00c64f7401980690692152c915802f11065144917836b06263b7c0c5803500de014a034c02f293a4f740a9814f0066018c0cd802b0022077c0db806900d600a41a18547028e01d407280ed0142048c366805a80d701a40cd8063036e077c0f5949d27ba053c0ab802b0b9a1b7400182990626084c21c84010c06021c09180e503660d0c02d80350d9a051a034c06303d652749ee8153029e00cc01883cf00d20a6418982130c16111c035842280d300ac0cd8063036e52749ee8011005201c40b281f301c2) (ReplayFast.packedGroup 6 0x2e00186bd12e61434012800110421ce40c486a91246121405d831b0322063c21583a50b5a080c3c682410e36065c431400592e62e3c002800b03120a94215801a802f00444b994bb002d00964b992131086210200dc0030002065c05a82450b0e006a00bc97310822e3c5858a8c80230cc4008400d9246222405c95a50dad000e00180170662003200bc003002200362b2800c802300441948058801b000c00b82e1052a4fe428980b1171d000e00b8003001a18740cd80250dbe20c48b1802b2a1200c2015c29909fa053c1ba90912a0614041de89912bfe51440234025802e000c015833d02ae00bc008861d033614b40368045004600fc050809d04e2173403440038006005c01280b1009d009600b800d000601c402b80250062012c151861d0dbe117c41c883710021c3c221835b14b6043410780cc804b02c4a84804e80070094040807d01120c0430e8017033614b405f80c100f61904001808b019e002c10e8a5f0b723e545e8806f03fa1a0c4128126800700940448301001a02fc320807b0182000c30e801703360b5c4be9131107220dc13788010fd214f45ae883504a2020c0668dc101621b247838102804b005c0e3808c801b005c0468017033614b401b802b002200bc19e800d0136017404c808f005a1734035400d802e00dc0ab802b005e003404280c301ce0092006c61d001a0c6400580230dbe117c41b88310ebe4b82006c33d002e1aac41b8251001a20fc0058271202900de03a861d002e015c060807b006e016400382ef2a0200f402886ab106e46b43f48605299a170c0664051806e0bbc0cd80a900a200c427e8ebf028640ca028c2ef240e01cc028883680eb0c0406c83010c3a5674069403d80ea19b401e4073816245140278be300e501fe03f84c5013d021e4b980d101a9018605a86370156021c084810700c211e40e48017042d021e31b80b512e205cc0ca8199068e021cab189c715c5001e00380f280ab001c02a408b800e022a06ac0070b81034e00385f6811b001c04640d1800e0682067c00702b1033600385a88197001c0f140c9800e0b72063c007034903160038aca8187001c06f40c1800e06d205fc0070b6102f600384b88173001c07840b7800e0482049c007012502be003830c815b001c43a40a9800e2e52052c0071231028e00381ae8143001c4c6409d800e262204dc00711ad026600388d28123001c517408f800e2c0a044c007175d02160038a988107001c5d44081800e242203ec007120901ee003833480eb001c5744073800e2f32038c00717ed01b60038c7480cf001c295405d800e2a1202bc00716cd013e0038bd8809b001c495404b800e249a022c00715a100fe0038b90807b001c5a74037800e2c4a016c0071411009600389f28047001c52a401f800e31a200bc00702650056014833b0af9004e1c48260801303040638208800f028c00385290012004c00a87030df6149c00b9159003e008c4448f42804705dc4448f98803f22248214007802600240038a7f0e060054aff8b8512e5001e8ac86530e0600540098009000e1b64363801f26920e1c8ef808300f6008cae580db27d1008e07c9605005a098c4b4401fa63629fc25b846d248d0056009800914521c0c02b927d2532194c29489150eee021c0a0922f14fd004e00980090a5228a42938017002a058c829401583362222009c33f0012066c003949902c6233c1b990568013005401f8009201e1a6c1a2815f05890026009801501f600fc329870312e628a40038025067a0cec37a80090a160dcc039801f07a200dca70837d05fe06c401881a71052008a01bc20d01ea57fc7d781791eb5008e3d381cb188d0026012803f002628a400a870301f60cec37a855d067a194c00380090046083407a95ff248e007c840402383965382004c03f0026005407d800914521c0c4b9802506760cf41518007007a57fc07a81d5121a008c4b88067087606f405b8275006e02f201ec03f0ca60054012892d002603ec0048a290e0625cc19d86f508ee157419e8003000e027422b806d152648bc92381670356074c00f803d152a04f484040258026005407d803f0e060084022801f2bfe009435140458026005407d803f00421c0c0038373001d00d6106817c8047059c4c84013802a00d400a803f0d8e000c00386d9002e194c381900f2932093c19d833d0aba004c02586a106ea4d2404082bb22060b04b02838909fe02bc011804510c1012e2ae9309096a0b141c2804b248e07a2025c10903a60212009c55d0006015c219927d253213fc48a87770026511c25382c100e202b40e880458c6604da01fc6fb29321bcc00a87030a4e005c00386d901f622244b98003008a04042808539031a491c03a4015802a00fc027804b0ca6149c23393e907560572025c04f00fa005402580310c3e001c058801f0ca6149c23393e906e201341d580d912fa06e418a8839033a016425d8801040a190432e85ad2aa604342da864516c9013e03e801528a202e402580310c3e001c058801f0db20f44329897d12e6036441c83150ec6200402c8641023619842d6826f033a0814aa9810d100a16d44658b650432032c8be403f802a02c485d83d10ca6149c46789670dea0cfc9988261029a00fa025c6d9079613ec32985270095005600b8703002a01f408a804f062a)) (q (ReplayFast.packedGroup 5 0x135482a81670071001e000833f000a02f41eb83510002481c4189095063a036400380ad0022003400782ef0d6a02940f88056800f0004002831d12e62c3428686ec800325cc0028013016e0024003850100ce23fc0008031240e20ec3898539031a002a009c005161a002401480070a0225cc03388ff000200c43148013031a1ce434492c680270014005c4d509d6024a000c00300520004082800b00aa07d427d816d2b4246041e680b3076a0824193400980120d140028b3f0126001c2758066802325cc056800d001e1ad41b6882508ba0072007c00d025e01c2004c003001e001c0008349001206340148501000a25cc10a883110761c4c29c820d016e0c1c020400f8006001c0008349033206540c681110a0225cc07f824900a607d421580310a7631743ed4009800600041a481990216001c00288ff012e00a4060894f25fe058c0af8161023a0814819901b208a419c776804300be01dc09c82ab04f5001e0018005000200a4003834925fe058c00481c0800f001c002834527620124806922e800f000c0148007000a03ec0858001004e49844b980d5001e0d242ae829b0065003e1a2800f0091003600280cc800f000c00080070692001497f800900ca00144a792ff12e603541068eb720d206047b140098536058c002894f019625cc04a847301b2035412d4007800600140008345001a001c80c8a010296035c00c82db03ed001e0018007000a0d144b993b1001203540028973045201fc0be400da7620082003c007000a021a003c34512e62e1400293b1006900160018001000a001cb1b8523001a0d24806922b245e0082006c00502ae01ea005c4fb00c1001e003800512e6055c35f96370a462144286800a800f000c00380110062481c41b87e9000a00040ab90bb2c6e03240b3800d05da0d2405782c4800f000c002800107a2148c4288151000d0046b1a80048017000c000801100f624b4007901d208e38f47ff87291d59001e00181110216004c12e400592e60014005800700da028c93c400780060014003800b022225cc903883710621fa48b1918f007e1adc8e689230b5a031c312803b003e03fc029400b800600c400386dd02da001c1878028800f000c0008007001600c40cb80b5044a04740fa817b2be2529a005c005018a01e44b94007800a002c00b89730a0e001c067805a800f01c4025804d0122001c31586df106e20ec3f48713000625cc28384c924e6466a00bc00512e6002c283800524f2002e01f804f27d6008a002c00312e614340088025002e211442187b30fd21c44371920724ce424c01881a3000a002c5298c67005e0a945eb80a701b1) (q (ReplayFast.packedGroup 1 0x1c19f8005017a059c00a4007800e01ec0004007800a25cc01780d1000e02dc2eb935329a610ea003c001067e001405e8007006213ec03380d1005e) (ReplayFast.packedGroup 0 0x6018c000807b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32855 : (runProg 6 (evenMask 217) (s32855,get4 s32855 0) p32855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h46 h58 h62 h64 h77 h78 h87 h91 h94 h96 h103 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s32855 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R Z7608 u46 46),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),Z5082,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1975,Z5676,Z1975,Z1975⟩,⟨(R u117 Z2740 117),Z6716,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4206 u87 87),Z7834,(R u68 Z171 68)⟩,⟨(R u96 Z1222 96),(R Z5204 u87 87),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5844 u124 124),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u57 Z2921 57),(R Z6949 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4356 u91 91),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1447,(R (R Z5324 u91 91) u124 124),Z1447,Z1447⟩,⟨Z2401,Z6160,Z2401,Z2401⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7191,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u15 Z722 15),Z4635,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u103 Z1792 103),(R Z5477 u91 91),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2598,Z6484,Z2598,Z2598⟩,⟨Z3591,Z7428,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3854,Z7673,(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),Z5106,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2025 103),(R Z5695 u124 124),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2757 53),Z6803,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z238,(R Z4252 u87 87),Z238,Z238⟩,⟨(R u121 Z1280 121),(R Z5228 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z5954,Z2220,Z2220⟩,⟨(R u121 Z2941 121),(R Z6998 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4407,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u15 Z1565 15),Z5362,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u103 Z2435 103),Z6226,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3359,(R Z7223 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z817 1),(R Z4663 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1834 4),(R (R Z5496 u91 91) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,(R Z6538 u94 94),Z2658,Z2658⟩,⟨Z3647,Z7453,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R Z7727 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1100,Z5158,Z1100,Z1100⟩,⟨Z2056,Z5798,Z2056,Z2056⟩,⟨(R u53 Z2810 53),Z6861,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z334,Z4291,Z334,Z334⟩,⟨(R Z1335 u94 94),(R Z5281 u87 87),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u42 Z2243 42),Z6020,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3014 57),(R Z7043 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4502 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1649 96),Z5402,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u128 Z2483 128),Z6342,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3471,(R Z7248 u94 94),Z3471,Z3471⟩⟩,⟨⟨Z892,(R Z4700 u124 124),Z892,Z892⟩,⟨(R u53 Z1879 53),Z5551,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2679,(R Z6588 u46 46),Z2679,Z2679⟩,⟨Z3725,(R Z7491 u94 94),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4158,Z7782,(R u4 Z154 4)⟩,⟨Z1135,Z5178,Z1135,Z1135⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5822,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R Z2883 u64 64),Z6911,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4322 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1358,(R (R Z5300 u87 87) u124 124),Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6086 u46 46),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7114 u46 46),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R Z4610 u124 124),(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨Z1739,(R Z5426 u91 91),Z1739,Z1739⟩,⟨(R u128 Z2500 128),Z6414,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3539,(R Z7283 u46 46),Z3539,Z3539⟩⟩,⟨⟨Z938,(R (R Z5058 u87 87) u91 91),Z938,Z938⟩,⟨(R Z1946 u46 46),(R Z5569 u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2717 u124 124),Z6656,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3762,Z7567,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3823,Z7641,(R u1 Z10 1)⟩,⟨(R u68 Z1004 68),Z5087,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2007 103),Z5681,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2744 117),(R Z6727 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4223 u87 87),(R Z7843 u46 46),(R u1 Z176 1)⟩,⟨(R Z1231 u87 87),(R (R Z5210 u87 87) u91 91),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2191,(R Z5851 u124 124),Z2191,Z2191⟩,⟨(R u57 Z2928 57),(R Z6967 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4367 u91 91),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1472 u13 13) u61 61),Z5332,(R (R Z1472 u13 13) u61 61),(R (R Z1472 u13 13) u61 61)⟩,⟨Z2407,(R Z6193 u94 94),Z2407,Z2407⟩,⟨Z3317,Z7196,Z3317,Z3317⟩⟩,⟨⟨(R u15 (R Z726 u13 13) 15),Z4645,(R u15 (R Z726 u13 13) 15),(R u15 (R Z726 u13 13) 15)⟩,⟨(R u103 Z1802 103),(R Z5482 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2607,Z6501,Z2607,Z2607⟩,⟨Z3596,(R Z7434 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,Z7679,(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),Z5110,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2029 103),Z5701,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6821,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R Z254 u14 14),Z4259,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1299,(R (R Z5232 u87 87) u124 124),Z1299,Z1299⟩,⟨Z2224,Z5974,Z2224,Z2224⟩,⟨(R u121 Z2945 121),Z7004,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4418,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u15 Z1569 15),Z5386,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u103 Z2444 103),Z6306,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3412,Z7229,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z845 65),Z4674,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),(R Z5502 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2663,(R Z6549 u94 94),Z2663,Z2663⟩,⟨Z3691,Z7458,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3885,(R Z7745 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1114,(R Z5162 u124 124),Z1114,Z1114⟩,⟨(R u103 Z2062 103),Z5803,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2833 117),Z6886,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4300,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1339 u94 94),(R Z5286 u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u42 Z2254 42),Z6042,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z3039 121),Z7071,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4511,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5407,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2487,(R Z6361 u94 94),Z2487,Z2487⟩,⟨Z3491,Z7257,Z3491,Z3491⟩⟩,⟨⟨Z901,Z4708,Z901,Z901⟩,⟨(R u117 Z1903 117),Z5555,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2689,Z6606,Z2689,Z2689⟩,⟨Z3732,Z7509,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4167,Z7788,(R u4 Z158 4)⟩,⟨Z1151,Z5183,Z1151,Z1151⟩,⟨(R u121 Z2121 121),Z5827,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2894 128),Z6915,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4338 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1366,(R Z5306 u87 87),Z1366,Z1366⟩,⟨(R (R Z2321 u13 13) u61 61),Z6114,(R (R Z2321 u13 13) u61 61),(R (R Z2321 u13 13) u61 61)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7133 u46 46) u94 94),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z687 77) 78),Z4619,(R u78 (R u77 Z687 77) 78),(R u78 (R u77 Z687 77) 78)⟩,⟨Z1761,(R Z5445 u91 91),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6430,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3548,Z7290,Z3548,Z3548⟩⟩,⟨⟨(R Z967 u91 91),(R Z5066 u87 87),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1962,(R Z5574 u124 124),Z1962,Z1962⟩,⟨(R u53 Z2724 53),Z6664,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3778,Z7576,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R Z7646 u94 94),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),(R Z5094 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2012 103),Z5686,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2749 117),Z6755,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4236 u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1248 57),(R (R Z5216 u87 87) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R Z5857 u124 124),Z2207,Z2207⟩,⟨(R u121 Z2932 121),Z6976,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4396,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u77 Z1490 77),(R Z5337 u124 124),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u15 Z2414 15),Z6210,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3331,Z7200,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z767 15),Z4650,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1815,(R Z5487 u91 91),Z1815,Z1815⟩,⟨Z2611,Z6512,Z2611,Z2611⟩,⟨Z3620,(R Z7440 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R Z7694 u94 94),(R u65 Z33 65)⟩,⟨Z1076,Z5129,Z1076,Z1076⟩,⟨Z2044,Z5789,Z2044,Z2044⟩,⟨(R u117 Z2783 117),Z6836,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4280,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1310 u58 58),(R Z5251 u87 87),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2234,(R Z5989 u94 94),Z2234,Z2234⟩,⟨(R u57 Z3000 57),(R Z7018 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4483,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1573 15),Z5392,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2461,Z6318,Z2461,Z2461⟩,⟨Z3418,Z7235,Z3418,Z3418⟩⟩,⟨⟨Z864,Z4680,Z864,Z864⟩,⟨(R u68 Z1857 68),Z5523,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2668,(R Z6558 u94 94),Z2668,Z2668⟩,⟨Z3708,(R Z7475 u46 46),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4122 u87 87),(R Z7756 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1123 u94 94),Z5168,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2067,(R Z5808 u124 124),Z2067,Z2067⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6898,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4304 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1344,(R Z5291 u87 87),Z1344,Z1344⟩,⟨Z2267,Z6058,Z2267,Z2267⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7078 u46 46),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),Z4596,(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨(R u65 Z1692 65),(R Z5412 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2492 128),Z6382,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3498,Z7262,Z3498,Z3498⟩⟩,⟨⟨Z913,(R Z4712 u124 124),Z913,Z913⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5560,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2693,Z6622,Z2693,Z2693⟩,⟨Z3738,(R Z7518 u46 46),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4178 u124 124),(R Z7808 u46 46),(R u68 Z163 68)⟩,⟨Z1186,Z5189,Z1186,Z1186⟩,⟨(R u121 Z2128 121),(R Z5832 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2900 128),(R Z6936 u94 94),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4345 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1403,(R Z5313 u91 91),Z1403,Z1403⟩,⟨(R u77 Z2334 77),(R Z6129 u94 94),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R Z3237 u61 61),(R Z7159 u46 46),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u78 Z696 78),Z4625,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1765,(R Z5449 u91 91),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6453 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3574,Z7408,Z3574,Z3574⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5070 u87 87) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1966,Z5580,Z1966,Z1966⟩,⟨(R u53 Z2729 53),Z6678,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3786,Z7586,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R Z7650 u94 94),(R u65 Z20 65)⟩,⟨Z1023,(R Z5098 u91 91),Z1023,Z1023⟩,⟨(R u103 Z2021 103),(R Z5690 u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2753,Z6787,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4244 u87 87) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),(R (R Z5221 u87 87) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2215,Z5865,Z2215,Z2215⟩,⟨(R u121 Z2937 121),Z6983,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z517,Z4401,Z517,Z517⟩,⟨(R u62 Z1518 62),Z5356,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u103 Z2429 103),(R Z6217 u46 46),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3352,Z7212,Z3352,Z3352⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4658,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1827 4),(R (R Z5491 u91 91) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2635,Z6526,Z2635,Z2635⟩,⟨Z3641,(R Z7448 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3877,Z7718,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,Z5134,Z1090,Z1090⟩,⟨(R Z2052 u39 39),(R Z5793 u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2805 u126 126),Z6851,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨Z281,Z4286,Z281,Z281⟩,⟨Z1328,(R Z5257 u87 87),Z1328,Z1328⟩,⟨Z2239,Z6006,Z2239,Z2239⟩,⟨(R u57 Z3010 57),Z7029,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4496,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1638 96),Z5397,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6334 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3460,Z7243,Z3460,Z3460⟩⟩,⟨⟨Z882,Z4691,Z882,Z882⟩,⟨(R u68 Z1863 68),Z5527,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2674,Z6570,Z2674,Z2674⟩,⟨Z3718,Z7481,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4130 u91 91),(R Z7766 u94 94),(R u4 Z144 4)⟩,⟨(R Z1127 u94 94),Z5173,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2082,Z5817,Z2082,Z2082⟩,⟨Z2869,Z6906,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z365 68),Z4312,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1350,(R (R Z5295 u87 87) u124 124),Z1350,Z1350⟩,⟨(R (R Z2291 u106 106) u124 124),Z6074,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7097 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u77 Z644 77),Z4604,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1712,(R Z5422 u91 91),Z1712,Z1712⟩,⟨(R u128 Z2496 128),Z6402,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3531,Z7275,Z3531,Z3531⟩⟩,⟨⟨Z922,(R Z4725 u124 124),Z922,Z922⟩,⟨Z1928,Z5565,Z1928,Z1928⟩,⟨(R Z2713 u124 124),Z6642,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3758,(R Z7528 u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4194 u87 87) u91 91),Z7821,(R u68 Z167 68)⟩,⟨Z1205,(R Z5199 u87 87),Z1205,Z1205⟩,⟨(R u42 Z2145 42),Z5839,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2904,Z6941,Z2904,Z2904⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4352 u91 91),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1420 u32 32),(R Z5320 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u78 Z2378 78),Z6146,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u128 Z3246 128),(R Z7167 u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u15 Z712 15),Z4630,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1788 u39 39),(R Z5473 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2576,Z6470,Z2576,Z2576⟩,⟨Z3583,Z7420,Z3583,Z3583⟩⟩,⟨⟨(R u4 Z982 4),Z5076,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1971,Z5672,Z1971,Z1971⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6690 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3794,(R Z7595 u94 94),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,(R Z7619 u46 46),(R u1 Z7 1)⟩,⟨(R u4 Z990 4),Z5083,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1976,(R Z5677 u124 124),Z1976,Z1976⟩,⟨(R u117 Z2741 117),Z6719,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4218 u87 87),Z7835,(R u68 Z172 68)⟩,⟨(R u96 Z1223 96),(R (R Z5205 u87 87) u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z5846,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u57 Z2922 57),Z6950,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z440,(R (R Z4358 u91 91) u124 124),Z440,Z440⟩,⟨(R Z1469 u61 61),(R Z5326 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2402,Z6162,Z2402,Z2402⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7192 u94 94),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u15 Z723 15),Z4636,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1794,(R (R Z5478 u91 91) u124 124),Z1794,Z1794⟩,⟨Z2599,Z6486,Z2599,Z2599⟩,⟨Z3593,Z7429,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R Z7674 u46 46),(R u65 Z25 65)⟩,⟨(R u53 Z1039 53),Z5107,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2026 103),Z5697,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6809,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4254 u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1288,(R Z5229 u87 87),Z1288,Z1288⟩,⟨Z2221,Z5958,Z2221,Z2221⟩,⟨(R u121 Z2942 121),Z7001,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4408,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1566,Z5382,Z1566,Z1566⟩,⟨(R u103 Z2438 103),Z6294,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3373,Z7224,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z823 1),(R Z4664 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1836 4),(R Z5498 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2660,(R Z6541 u94 94),Z2660,Z2660⟩,⟨Z3649,Z7455,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R Z7736 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1103,Z5159,Z1103,Z1103⟩,⟨(R u103 Z2058 103),(R Z5799 u124 124),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2817 53),(R Z6874 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4294,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1336 u94 94),(R (R Z5282 u87 87) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u42 Z2245 42),Z6022,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3015 57),Z7044,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4504 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5403,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2484,Z6350,Z2484,Z2484⟩,⟨Z3472,(R Z7252 u94 94),Z3472,Z3472⟩⟩,⟨⟨Z895,Z4705,Z895,Z895⟩,⟨(R u53 Z1881 53),Z5552,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2680,Z6592,Z2680,Z2680⟩,⟨Z3727,Z7501,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4159,(R Z7783 u46 46),(R u4 Z155 4)⟩,⟨Z1137,Z5179,Z1137,Z1137⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5823,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R Z2885 u64 64),Z6912,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4323 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1361,(R Z5302 u87 87),Z1361,Z1361⟩,⟨(R (R (R Z2318 u13 13) u46 46) u61 61),Z6092,(R (R (R Z2318 u13 13) u46 46) u61 61),(R (R (R Z2318 u13 13) u46 46) u61 61)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z7119,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z682 77) 78),(R Z4611 u124 124),(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,⟨Z1741,(R Z5427 u91 91),Z1741,Z1741⟩,⟨Z2502,Z6418,Z2502,Z2502⟩,⟨Z3540,Z7284,Z3540,Z3540⟩⟩,⟨⟨Z941,(R Z5059 u87 87),Z941,Z941⟩,⟨(R Z1949 u46 46),Z5571,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2718 u124 124),(R Z6658 u46 46),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3763,(R Z7568 u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3826,(R Z7643 u94 94),(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),(R Z5088 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2008 103),Z5682,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2745 117),Z6728,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4228 u87 87),(R Z7844 u46 46),(R u1 Z182 1)⟩,⟨Z1235,(R (R Z5213 u87 87) u91 91),Z1235,Z1235⟩,⟨Z2194,Z5853,Z2194,Z2194⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z6968,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4368 u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1473 u13 13) u61 61),Z5333,(R (R Z1473 u13 13) u61 61),(R (R Z1473 u13 13) u61 61)⟩,⟨(R u15 Z2408 15),(R Z6194 u94 94),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3321,Z7197,Z3321,Z3321⟩⟩,⟨⟨(R u15 (R Z731 u13 13) 15),Z4646,(R u15 (R Z731 u13 13) 15),(R u15 (R Z731 u13 13) 15)⟩,⟨(R u103 Z1803 103),(R Z5483 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2608,Z6502,Z2608,Z2608⟩,⟨Z3599,Z7435,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R Z7682 u46 46),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),Z5111,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,(R Z5702 u124 124),Z2030,Z2030⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6823,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u78 Z262 78),Z4266,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1300,(R Z5234 u87 87),Z1300,Z1300⟩,⟨Z2225,Z5978,Z2225,Z2225⟩,⟨(R u121 Z2981 121),(R Z7005 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4419,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u15 Z1570 15),(R Z5387 u124 124),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2450 u79 79),(R Z6309 u94 94),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3413,Z7232,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z849 65),Z4676,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),(R (R Z5503 u91 91) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2665,(R Z6550 u94 94),Z2665,Z2665⟩,⟨Z3692,Z7459,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3886,(R (R Z7750 u46 46) u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1115,Z5164,Z1115,Z1115⟩,⟨(R u103 Z2064 103),(R Z5804 u124 124),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2834 117),(R Z6891 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4301 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1340 u94 94),(R Z5287 u87 87),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u42 Z2255 42),Z6046,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7072 u94 94),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4512,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1659,Z5408,Z1659,Z1659⟩,⟨(R u128 Z2488 128),(R Z6362 u94 94),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3493,Z7259,Z3493,Z3493⟩⟩,⟨⟨Z905,(R Z4709 u124 124),Z905,Z905⟩,⟨(R u117 Z1905 117),(R Z5556 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2690,Z6610,Z2690,Z2690⟩,⟨Z3733,Z7510,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4174,Z7789,(R u68 Z160 68)⟩,⟨Z1153,(R Z5184 u124 124),Z1153,Z1153⟩,⟨(R u121 Z2123 121),Z5828,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2897,Z6933,Z2897,Z2897⟩⟩,⟨⟨Z384,(R Z4340 u91 91),Z384,Z384⟩,⟨Z1367,(R (R Z5307 u87 87) u124 124),Z1367,Z1367⟩,⟨(R u77 Z2325 77),Z6118,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7134 u94 94),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4620,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1762 u106 106),(R Z5446 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6434 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3550,Z7400,Z3550,Z3550⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5067 u87 87),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1963,Z5576,Z1963,Z1963⟩,⟨(R u53 Z2725 53),Z6666,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3780,(R Z7578 u94 94),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R Z7647 u94 94),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),(R Z5095 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2014 103),Z5687,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2750 117),Z6761,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4238 u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1251 57),(R (R Z5217 u87 87) u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2210,Z5859,Z2210,Z2210⟩,⟨(R u121 Z2933 121),(R Z6978 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z506 15),Z4397,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1495 u94 94),Z5339,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u15 Z2417 15),Z6212,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3337,Z7204,Z3337,Z3337⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4652,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1818,(R Z5488 u91 91),Z1818,Z1818⟩,⟨Z2613,Z6514,Z2613,Z2613⟩,⟨Z3632,Z7441,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R Z7701 u46 46),(R u65 Z34 65)⟩,⟨Z1082,Z5130,Z1082,Z1082⟩,⟨Z2045,Z5790,Z2045,Z2045⟩,⟨(R u117 Z2785 117),(R Z6839 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4282,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1311 u58 58),(R Z5252 u87 87),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2236,(R Z5990 u94 94),Z2236,Z2236⟩,⟨(R u57 Z3001 57),(R Z7023 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4484,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1583 96),Z5393,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2463,Z6322,Z2463,Z2463⟩,⟨Z3422,(R Z7238 u94 94),Z3422,Z3422⟩⟩,⟨⟨Z869,(R Z4682 u124 124),Z869,Z869⟩,⟨(R u68 Z1859 68),Z5524,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2669,(R Z6560 u94 94),Z2669,Z2669⟩,⟨Z3710,Z7476,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4126,(R (R Z7759 u46 46) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1124 u94 94),(R Z5169 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2068,(R Z5811 u124 124),Z2068,Z2068⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6902,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4309,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1346,(R Z5292 u87 87),Z1346,Z1346⟩,⟨Z2275,(R Z6061 u94 94),Z2275,Z2275⟩,⟨(R (R Z3075 u58 58) u64 64),Z7079,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z4599,(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨(R u65 Z1694 65),Z5414,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2493,(R Z6386 u46 46),Z2493,Z2493⟩,⟨Z3501,Z7263,Z3501,Z3501⟩⟩,⟨⟨Z914,Z4717,Z914,Z914⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5561,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2695,Z6630,Z2695,Z2695⟩,⟨Z3739,Z7520,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4186,(R Z7812 u46 46),(R u68 Z164 68)⟩,⟨Z1189,(R Z5191 u124 124),Z1189,Z1189⟩,⟨(R Z2131 u106 106),Z5834,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2901,Z6937,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z396 1),(R Z4346 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1404,(R Z5315 u91 91),Z1404,Z1404⟩,⟨(R u77 Z2336 77),(R Z6130 u94 94),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u128 Z3243 128),Z7160,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4626,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1773,(R Z5450 u91 91),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6454 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3575,Z7411,Z3575,Z3575⟩⟩,⟨⟨(R u4 Z976 4),(R Z5072 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1967,(R Z5581 u124 124),Z1967,Z1967⟩,⟨(R u53 Z2731 53),Z6680,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3787,(R Z7588 u94 94),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,(R Z7656 u46 46),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),(R (R Z5099 u91 91) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2022 103),Z5692,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2754 53),(R Z6789 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4249 u87 87),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R u121 Z1270 121),(R Z5223 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,(R Z5867 u124 124),Z2216,Z2216⟩,⟨(R u121 Z2938 121),Z6989,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z523,Z4403,Z523,Z523⟩,⟨(R (R Z1521 u14 14) u32 32),Z5358,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2430,(R Z6218 u46 46),Z2430,Z2430⟩,⟨Z3353,(R Z7217 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4660,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u4 Z1828 4),(R Z5493 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2639,(R Z6533 u94 94),Z2639,Z2639⟩,⟨Z3642,(R (R Z7449 u46 46) u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3878,Z7720,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,(R Z5135 u124 124),Z1093,Z1093⟩,⟨(R Z2053 u39 39),Z5795,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2806,(R Z6852 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z289 15),Z4287,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1329,(R Z5277 u87 87),Z1329,Z1329⟩,⟨Z2240,Z6010,Z2240,Z2240⟩,⟨(R u57 Z3011 57),(R Z7031 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4498,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5398,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6336 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3462,(R Z7244 u46 46),Z3462,Z3462⟩⟩,⟨⟨Z885,Z4692,Z885,Z885⟩,⟨(R u68 Z1864 68),Z5528,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2675,Z6581,Z2675,Z2675⟩,⟨Z3719,(R Z7483 u46 46),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4131 u91 91),(R Z7772 u46 46),(R u4 Z145 4)⟩,⟨(R Z1128 u94 94),Z5174,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,Z5818,Z2083,Z2083⟩,⟨Z2878,(R Z6907 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z366 68),(R Z4314 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1351,(R Z5297 u87 87),Z1351,Z1351⟩,⟨(R (R Z2292 u106 106) u124 124),Z6078,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7098,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u77 Z645 77),Z4606,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u42 Z1726 42),(R Z5423 u91 91),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u128 Z2497 128),Z6406,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3534,Z7278,Z3534,Z3534⟩⟩,⟨⟨Z924,(R Z4726 u124 124),Z924,Z924⟩,⟨Z1936,Z5566,Z1936,Z1936⟩,⟨(R Z2714 u124 124),Z6646,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3759,(R Z7535 u46 46),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4197 u87 87),Z7825,(R u68 Z168 68)⟩,⟨(R Z1207 u32 32),(R Z5200 u87 87),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u42 Z2151 42),(R Z5840 u124 124),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u128 Z2905 128),(R Z6942 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4353 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1431 96),(R Z5321 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u78 Z2383 78),Z6148,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u128 Z3247 128),(R Z7168 u46 46),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4632,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1789,(R Z5474 u91 91),Z1789,Z1789⟩,⟨(R Z2581 u58 58),Z6474,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3585,Z7421,Z3585,Z3585⟩⟩,⟨⟨(R u4 Z984 4),Z5079,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1972,Z5673,Z1972,Z1972⟩,⟨(R u117 Z2737 117),(R Z6692 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3795,Z7600,Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3803,(R Z7628 u46 46),(R u1 Z8 1)⟩,⟨(R u68 Z999 68),Z5084,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2004 103),Z5679,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2742 117),Z6722,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4220 u87 87),(R Z7837 u46 46),(R u68 Z173 68)⟩,⟨(R u96 Z1226 96),(R Z5207 u87 87),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R Z5847 u124 124),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u57 Z2926 57),Z6956,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4365 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1470 u13 13) u61 61),Z5328,(R (R Z1470 u13 13) u61 61),(R (R Z1470 u13 13) u61 61)⟩,⟨Z2404,Z6174,Z2404,Z2404⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7193,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4638 u124 124),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u103 Z1796 103),(R Z5480 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2601,(R Z6493 u94 94),Z2601,Z2601⟩,⟨Z3594,(R Z7430 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,Z7675,(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),Z5108,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2027 103),Z5698,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2759 53),(R Z6819 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4257,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1289,(R Z5230 u87 87),Z1289,Z1289⟩,⟨Z2222,Z5962,Z2222,Z2222⟩,⟨(R u121 Z2943 121),Z7002,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,(R Z4410 u124 124),Z546,Z546⟩,⟨(R u15 Z1567 15),Z5383,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2439,Z6298,Z2439,Z2439⟩,⟨Z3375,Z7227,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),Z4670,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),(R Z5499 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2661,(R Z6545 u94 94),Z2661,Z2661⟩,⟨Z3651,Z7456,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R (R Z7737 u46 46) u94 94),Z88⟩,⟨Z1105,Z5160,Z1105,Z1105⟩,⟨(R u103 Z2059 103),Z5801,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2819 53),(R Z6878 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4295,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1337 u94 94),(R Z5284 u87 87),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2248,Z6030,Z2248,Z2248⟩,⟨(R u121 Z3036 121),Z7050,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4509,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5404,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2485,Z6354,Z2485,Z2485⟩,⟨Z3488,(R (R Z7253 u46 46) u94 94),Z3488,Z3488⟩⟩,⟨⟨Z897,Z4706,Z897,Z897⟩,⟨(R u53 Z1888 53),Z5553,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2681,Z6594,Z2681,Z2681⟩,⟨Z3729,(R Z7502 u94 94),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4164,Z7784,(R u4 Z156 4)⟩,⟨Z1141,(R Z5180 u124 124),Z1141,Z1141⟩,⟨(R u57 Z2095 57),Z5824,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2890 128),(R Z6913 u46 46),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4324 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1363,(R Z5303 u87 87),Z1363,Z1363⟩,⟨(R (R (R Z2319 u13 13) u46 46) u61 61),Z6094,(R (R (R Z2319 u13 13) u46 46) u61 61),(R (R (R Z2319 u13 13) u46 46) u61 61)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R Z7124 u46 46),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u78 (R u77 Z683 77) 78),(R Z4612 u124 124),(R u78 (R u77 Z683 77) 78),(R u78 (R u77 Z683 77) 78)⟩,⟨Z1744,(R (R Z5428 u91 91) u124 124),Z1744,Z1744⟩,⟨Z2507,Z6422,Z2507,Z2507⟩,⟨Z3546,Z7285,Z3546,Z3546⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5064 u87 87),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R Z1950 u46 46),Z5572,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2721 53),(R Z6660 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3775,(R Z7574 u46 46),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3827,(R Z7644 u94 94),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),(R Z5090 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2009 103),Z5683,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2747 117),Z6739,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4230 u87 87),Z7846,(R u65 Z202 65)⟩,⟨(R u57 Z1239 57),(R (R Z5214 u87 87) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R Z5854 u124 124),Z2196,Z2196⟩,⟨(R u121 Z2930 121),(R Z6972 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z493,Z4390,Z493,Z493⟩,⟨(R u77 Z1485 77),Z5335,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u15 Z2411 15),Z6202,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3323,(R Z7198 u46 46),Z3323,Z3323⟩⟩,⟨⟨Z758,Z4647,Z758,Z758⟩,⟨Z1805,(R Z5484 u91 91),Z1805,Z1805⟩,⟨Z2609,Z6506,Z2609,Z2609⟩,⟨Z3601,Z7438,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R Z7688 u94 94),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R Z5112 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2041,Z5704,Z2041,Z2041⟩,⟨(R u117 Z2780 117),(R Z6825 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4268,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1302,(R Z5249 u87 87),Z1302,Z1302⟩,⟨Z2228,Z5982,Z2228,Z2228⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7006,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u4 Z555 4),Z4478,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1571,Z5389,Z1571,Z1571⟩,⟨Z2454,(R Z6310 u94 94),Z2454,Z2454⟩,⟨Z3415,Z7233,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z854 65),Z4678,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1853 68),(R Z5505 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2666,(R (R Z6553 u46 46) u94 94),Z2666,Z2666⟩,⟨Z3696,(R Z7464 u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3938,(R Z7754 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1118,Z5165,Z1118,Z1118⟩,⟨(R u103 Z2065 103),Z5806,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6892,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4302 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1342,(R Z5288 u87 87),Z1342,Z1342⟩,⟨(R u42 Z2256 42),Z6050,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3072,Z7076,Z3072,Z3072⟩⟩,⟨⟨Z595,Z4590,Z595,Z595⟩,⟨(R u1 Z1663 1),(R Z5409 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2490 128),Z6366,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3495,Z7260,Z3495,Z3495⟩⟩,⟨⟨Z908,(R Z4710 u124 124),Z908,Z908⟩,⟨(R u117 Z1907 117),Z5558,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2691,(R Z6614 u46 46),Z2691,Z2691⟩,⟨Z3735,(R Z7512 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4175,(R Z7791 u46 46),(R u68 Z161 68)⟩,⟨Z1155,Z5186,Z1155,Z1155⟩,⟨(R u121 Z2125 121),(R Z5829 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2898,Z6934,Z2898,Z2898⟩⟩,⟨⟨Z387,(R Z4342 u91 91),Z387,Z387⟩,⟨Z1394,(R Z5309 u87 87),Z1394,Z1394⟩,⟨(R u77 Z2328 77),Z6122,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7141 u46 46),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z691 78),Z4622,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1763 u106 106),(R Z5447 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6442,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3551,(R Z7401 u94 94),Z3551,Z3551⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5068 u87 87),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1964,Z5577,Z1964,Z1964⟩,⟨(R u53 Z2726 53),(R Z6673 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3782,Z7579,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R (R Z7648 u46 46) u94 94),(R u1 Z16 1)⟩,⟨(R u68 Z1015 68),(R Z5096 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2016 103),Z5688,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2751 117),Z6781,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4240 u87 87),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u57 Z1253 57),(R (R Z5218 u87 87) u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2212,(R Z5861 u124 124),Z2212,Z2212⟩,⟨(R u121 Z2934 121),Z6979,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z509,Z4398,Z509,Z509⟩,⟨(R u62 Z1507 62),Z5354,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u15 Z2420 15),Z6213,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3341,(R Z7205 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4654,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1822 4),(R Z5489 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2623,(R Z6518 u46 46),Z2623,Z2623⟩,⟨Z3635,(R Z7444 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R Z7708 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,Z5131,Z1087,Z1087⟩,⟨Z2047,Z5791,Z2047,Z2047⟩,⟨(R u117 Z2786 117),(R Z6845 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4283,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1316,(R Z5254 u87 87),Z1316,Z1316⟩,⟨Z2237,Z5998,Z2237,Z2237⟩,⟨(R u57 Z3002 57),(R Z7027 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4488,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5394 u124 124),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2472,Z6326,Z2472,Z2472⟩,⟨Z3424,Z7239,Z3424,Z3424⟩⟩,⟨⟨Z871,Z4689,Z871,Z871⟩,⟨(R u68 Z1860 68),Z5525,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2671,(R Z6561 u94 94),Z2671,Z2671⟩,⟨Z3713,(R Z7479 u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4127,(R Z7760 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1125,Z5171,Z1125,Z1125⟩,⟨Z2071,Z5813,Z2071,Z2071⟩,⟨Z2859,Z6904,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z353 4),Z4310,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1347,(R Z5293 u87 87),Z1347,Z1347⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6062 u94 94),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3076 u58 58),Z7086,(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),Z4600,(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨(R u65 Z1700 65),(R Z5416 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2494 128),Z6390,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3505,(R Z7268 u46 46),Z3505,Z3505⟩⟩,⟨⟨Z915,Z4718,Z915,Z915⟩,⟨(R u117 Z1914 117),Z5562,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2704,Z6634,Z2704,Z2704⟩,⟨Z3741,(R Z7522 u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4188,Z7818,(R u68 Z165 68)⟩,⟨Z1192,(R (R Z5193 u87 87) u91 91),Z1192,Z1192⟩,⟨(R u42 Z2138 42),(R Z5836 u124 124),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u128 Z2902 128),Z6938,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4347 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1415 u32 32),(R Z5318 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2342,Z6134,Z2342,Z2342⟩,⟨(R u128 Z3244 128),(R Z7163 u46 46),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4627,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1779,(R (R Z5451 u91 91) u124 124),Z1779,Z1779⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6456 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3577,Z7412,Z3577,Z3577⟩⟩,⟨⟨(R u4 Z978 4),(R Z5073 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1968,Z5583,Z1968,Z1968⟩,⟨(R u53 Z2732 53),Z6682,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3789,(R Z7589 u94 94),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,Z7657,(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),(R Z5101 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2023 103),Z5693,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6790,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R Z4250 u87 87),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R u121 Z1271 121),(R Z5226 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,(R Z5870 u124 124),Z2217,Z2217⟩,⟨(R u121 Z2939 121),(R Z6992 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4405,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1553,Z5359,Z1553,Z1553⟩,⟨(R u103 Z2432 103),Z6222,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3355,Z7218,Z3355,Z3355⟩⟩,⟨⟨(R u96 Z804 96),(R Z4661 u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1831 4),(R Z5494 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2647,(R Z6534 u94 94),Z2647,Z2647⟩,⟨Z3644,(R Z7450 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R Z7723 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1098,Z5137,Z1098,Z1098⟩,⟨(R Z2054 u39 39),Z5796,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u53 Z2807 53),Z6853,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z295 15),Z4288,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1330,(R Z5278 u87 87),Z1330,Z1330⟩,⟨Z2241,(R Z6014 u46 46),Z2241,Z2241⟩,⟨(R u57 Z3012 57),Z7034,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4499,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5399,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6338,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3467,Z7245,Z3467,Z3467⟩⟩,⟨⟨Z888,Z4694,Z888,Z888⟩,⟨Z1871,(R Z5529 u124 124),Z1871,Z1871⟩,⟨Z2677,Z6582,Z2677,Z2677⟩,⟨Z3721,(R Z7484 u46 46),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4134,Z7773,(R u4 Z146 4)⟩,⟨Z1130,(R Z5175 u124 124),Z1130,Z1130⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5819,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z2880 u64 64),Z6908,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4316 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1353,(R Z5298 u87 87),Z1353,Z1353⟩,⟨(R Z2293 u124 124),Z6081,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7103 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u77 Z651 77) u79 79),Z4608,(R (R u77 Z651 77) u79 79),(R (R u77 Z651 77) u79 79)⟩,⟨(R u42 Z1729 42),(R Z5424 u91 91),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2498,(R Z6409 u94 94),Z2498,Z2498⟩,⟨Z3536,(R Z7279 u46 46),Z3536,Z3536⟩⟩,⟨⟨Z930,(R Z4727 u124 124),Z930,Z930⟩,⟨Z1937,Z5567,Z1937,Z1937⟩,⟨Z2715,Z6653,Z2715,Z2715⟩,⟨Z3760,Z7536,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4198 u87 87),(R Z7827 u46 46),(R u68 Z169 68)⟩,⟨(R Z1208 u32 32),(R Z5201 u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z5842,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨Z2908,Z6943,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),(R Z4354 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1432 96),(R Z5322 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u78 Z2389 78),Z6150,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3263,Z7189,Z3263,Z3263⟩⟩,⟨⟨(R u15 Z714 15),Z4633,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1790 u39 39),(R Z5475 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2582 u58 58),(R Z6478 u46 46),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3586,(R Z7424 u94 94),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z986 4),Z5080,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,Z5674,Z1973,Z1973⟩,⟨(R u117 Z2738 117),(R Z6694 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3797,(R Z7601 u46 46),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3806,(R Z7633 u94 94),(R u1 Z9 1)⟩,⟨(R u68 Z1002 68),(R Z5085 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2005 103),Z5680,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2743 117),Z6725,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4222 u87 87),(R Z7838 u46 46),(R u68 Z174 68)⟩,⟨(R u96 Z1228 96),(R (R Z5208 u87 87) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2189,Z5849,Z2189,Z2189⟩,⟨(R u57 Z2927 57),(R Z6961 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4366 u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1471 u13 13) u61 61),Z5331,(R (R Z1471 u13 13) u61 61),(R (R Z1471 u13 13) u61 61)⟩,⟨(R u15 Z2405 15),Z6186,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),Z7194,(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4640 u124 124),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1799,(R Z5481 u91 91),Z1799,Z1799⟩,⟨Z2602,(R Z6494 u94 94),Z2602,Z2602⟩,⟨Z3595,Z7431,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R Z7678 u46 46),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),Z5109,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2028 103),(R Z5699 u124 124),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2760 53),Z6820,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z251,Z4258,Z251,Z251⟩,⟨Z1291,(R Z5231 u87 87),Z1291,Z1291⟩,⟨Z2223,Z5970,Z2223,Z2223⟩,⟨(R u121 Z2944 121),Z7003,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4417,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1568,Z5385,Z1568,Z1568⟩,⟨(R u103 Z2441 103),Z6302,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3378,(R Z7228 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z843 65),Z4672,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),(R (R Z5500 u91 91) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2662,(R Z6546 u94 94),Z2662,Z2662⟩,⟨Z3675,(R Z7457 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,(R Z7738 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1108,Z5161,Z1108,Z1108⟩,⟨(R u103 Z2061 103),Z5802,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2821 53),Z6884,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4298,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1338,(R Z5285 u87 87),Z1338,Z1338⟩,⟨(R u42 Z2253 42),Z6034,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u121 Z3037 121),Z7068,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4510,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5405 u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2486 128),Z6358,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3489,(R Z7254 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z899,Z4707,Z899,Z899⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5554,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2684,Z6602,Z2684,Z2684⟩,⟨Z3730,Z7503,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4166,(R Z7787 u46 46),(R u4 Z157 4)⟩,⟨Z1146,Z5182,Z1146,Z1146⟩,⟨(R u57 Z2102 57),(R Z5825 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z2893 128),Z6914,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4334 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1364,(R (R Z5304 u87 87) u124 124),Z1364,Z1364⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),Z6110,(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,⟨Z3211,(R Z7128 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u78 (R u77 Z685 77) 78),Z4618,(R u78 (R u77 Z685 77) 78),(R u78 (R u77 Z685 77) 78)⟩,⟨(R Z1760 u106 106),(R Z5430 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6426,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3547,(R Z7287 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R Z966 u87 87),(R Z5065 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1961,Z5573,Z1961,Z1961⟩,⟨(R u53 Z2722 53),Z6662,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3776,Z7575,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3828,(R Z7645 u94 94),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),(R Z5093 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2010 103),(R Z5684 u124 124),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2748 117),Z6753,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R Z4234 u87 87),(R Z7849 u46 46),(R u77 (R u65 Z206 65) 77)⟩,⟨(R u57 Z1242 57),(R (R Z5215 u87 87) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z5856,Z2198,Z2198⟩,⟨(R u121 Z2931 121),Z6973,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z499 15),Z4394,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u77 Z1487 77),Z5336,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2413,Z6206,Z2413,Z2413⟩,⟨Z3325,Z7199,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z765 15),Z4648,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u103 Z1808 103),(R (R Z5485 u91 91) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2610,Z6510,Z2610,Z2610⟩,⟨Z3613,Z7439,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R (R Z7693 u46 46) u94 94),(R u65 Z32 65)⟩,⟨(R Z1070 u87 87),Z5114,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2042,(R Z5706 u124 124),Z2042,Z2042⟩,⟨(R u117 Z2782 117),Z6826,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z264,Z4278,Z264,Z264⟩,⟨Z1305,(R Z5250 u87 87),Z1305,Z1305⟩,⟨Z2233,Z5986,Z2233,Z2233⟩,⟨Z2999,Z7007,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z557 4),Z4480,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u15 Z1572 15),Z5390,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2459,(R Z6312 u94 94),Z2459,Z2459⟩,⟨Z3417,(R Z7234 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z859,Z4679,Z859,Z859⟩,⟨(R u68 Z1854 68),(R (R Z5507 u91 91) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,(R Z6557 u94 94),Z2667,Z2667⟩,⟨Z3707,Z7474,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3970,(R (R Z7755 u46 46) u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1121,Z5166,Z1121,Z1121⟩,⟨(R u103 Z2066 103),Z5807,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2843 117),(R Z6897 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4303 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1343,(R (R Z5289 u87 87) u124 124),Z1343,Z1343⟩,⟨(R u42 Z2258 42),Z6054,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R (R Z3073 u58 58) u64 64),Z7077,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),Z4594,(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R u65 Z1689 65),Z5411,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2491,Z6370,Z2491,Z2491⟩,⟨Z3496,(R Z7261 u46 46),Z3496,Z3496⟩⟩,⟨⟨Z911,(R Z4711 u124 124),Z911,Z911⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5559,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2692,Z6618,Z2692,Z2692⟩,⟨Z3737,Z7513,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4176,(R Z7804 u46 46),(R u68 Z162 68)⟩,⟨Z1182,(R Z5187 u124 124),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5831,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2899 128),Z6935,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4344 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1398,(R (R Z5311 u87 87) u124 124),Z1398,Z1398⟩,⟨(R u77 Z2330 77),Z6126,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7158,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z693 78),Z4624,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1764 u106 106),(R Z5448 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6450,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3566,Z7402,Z3566,Z3566⟩⟩,⟨⟨Z970,(R Z5069 u87 87),Z970,Z970⟩,⟨Z1965,(R Z5578 u124 124),Z1965,Z1965⟩,⟨(R u53 Z2728 53),(R Z6674 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3784,(R Z7584 u46 46),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R Z7649 u94 94),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R Z5097 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2018 103),Z5689,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2752 117),Z6784,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4242 u87 87) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z5219 u87 87) u91 91) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2213,(R Z5863 u124 124),Z2213,Z2213⟩,⟨(R u121 Z2936 121),(R Z6982 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4399,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u62 Z1509 62),Z5355,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2428,Z6214,Z2428,Z2428⟩,⟨Z3351,Z7206,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z797 78),Z4656,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1825 4),(R Z5490 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2634,Z6524,Z2634,Z2634⟩,⟨Z3639,(R Z7447 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,Z7709,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z5132,Z1088,Z1088⟩,⟨(R Z2051 u39 39),Z5792,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u117 Z2789 117),Z6848,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z277,Z4284,Z277,Z277⟩,⟨Z1317,(R (R Z5255 u87 87) u124 124),Z1317,Z1317⟩,⟨Z2238,Z6002,Z2238,Z2238⟩,⟨(R u57 Z3003 57),Z7028,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4491,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1637 96),Z5396,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6330,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3427,Z7242,Z3427,Z3427⟩⟩,⟨⟨Z875,Z4690,Z875,Z875⟩,⟨(R u68 Z1862 68),Z5526,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2673,(R Z6562 u94 94),Z2673,Z2673⟩,⟨Z3716,Z7480,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4129 u91 91),(R (R Z7763 u46 46) u94 94),(R u4 Z143 4)⟩,⟨(R Z1126 u94 94),Z5172,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2072,(R Z5815 u124 124),Z2072,Z2072⟩,⟨Z2865,Z6905,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z361 68),Z4311,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1349,(R Z5294 u87 87),Z1349,Z1349⟩,⟨(R Z2290 u106 106),Z6070,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z7091 u46 46),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),Z4602,(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨Z1706,(R Z5419 u91 91),Z1706,Z1706⟩,⟨Z2495,Z6394,Z2495,Z2495⟩,⟨Z3506,Z7269,Z3506,Z3506⟩⟩,⟨⟨Z917,Z4720,Z917,Z917⟩,⟨Z1924,(R Z5563 u124 124),Z1924,Z1924⟩,⟨Z2705,(R Z6638 u46 46),Z2705,Z2705⟩,⟨Z3756,(R (R Z7527 u46 46) u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4190 u87 87),(R Z7819 u46 46),(R u68 Z166 68)⟩,⟨(R Z1203 u32 32),(R Z5194 u87 87),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u42 Z2140 42),Z5838,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u128 Z2903 128),Z6940,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4350 u91 91),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1417 u32 32),(R Z5319 u91 91),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2376,Z6138,Z2376,Z2376⟩,⟨(R u128 Z3245 128),Z7164,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4628,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1787 u39 39),(R Z5453 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2560,Z6462,Z2560,Z2560⟩,⟨Z3578,Z7414,Z3578,Z3578⟩⟩,⟨⟨(R u4 Z980 4),Z5074,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1970,(R Z5585 u124 124),Z1970,Z1970⟩,⟨(R u53 Z2735 53),(R Z6689 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3793,(R (R Z7593 u46 46) u94 94),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3841,Z7667,(R u65 Z23 65)⟩,⟨(R u53 Z1036 53),Z5103,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2024 103),Z5694,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2756 53),Z6797,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z228,(R Z4251 u87 87),Z228,Z228⟩,⟨(R u121 Z1279 121),(R Z5227 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z5914 u94 94),Z2219,Z2219⟩,⟨(R u121 Z2940 121),(R (R Z6997 u46 46) u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4406,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1564,(R Z5360 u124 124),Z1564,Z1564⟩,⟨Z2433,Z6224,Z2433,Z2433⟩,⟨Z3357,Z7220,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z814 1),(R Z4662 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),(R Z5495 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,(R Z6537 u94 94),Z2649,Z2649⟩,⟨Z3645,(R Z7451 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,Z7724,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1099,Z5157,Z1099,Z1099⟩,⟨(R Z2055 u39 39),Z5797,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2808 53),Z6857,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4290,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1334,(R Z5279 u87 87),Z1334,Z1334⟩,⟨Z2242,Z6018,Z2242,Z2242⟩,⟨(R u57 Z3013 57),Z7038,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4500,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5400 u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2481,Z6340,Z2481,Z2481⟩,⟨Z3470,Z7246,Z3470,Z3470⟩⟩,⟨⟨Z891,(R Z4698 u124 124),Z891,Z891⟩,⟨(R u53 Z1877 53),Z5531,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2678,(R Z6585 u46 46),Z2678,Z2678⟩,⟨Z3722,Z7486,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4143,Z7777,(R u4 Z153 4)⟩,⟨Z1134,Z5177,Z1134,Z1134⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z5820 u124 124),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R Z2881 u64 64),Z6909,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4321 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1355,(R Z5299 u87 87),Z1355,Z1355⟩,⟨(R (R Z2294 u106 106) u124 124),Z6082,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z7108 u94 94),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z679 77) 78),(R Z4609 u124 124),(R u78 (R u77 Z679 77) 78),(R u78 (R u77 Z679 77) 78)⟩,⟨Z1735,(R Z5425 u91 91),Z1735,Z1735⟩,⟨(R u128 Z2499 128),(R Z6410 u94 94),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3538,Z7280,Z3538,Z3538⟩⟩,⟨⟨Z935,(R Z4728 u124 124),Z935,Z935⟩,⟨(R Z1945 u46 46),Z5568,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2716 u124 124),Z6654,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3761,(R Z7562 u46 46),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4199 u87 87),(R Z7833 u46 46),(R u68 Z170 68)⟩,⟨(R u96 Z1219 96),(R Z5203 u87 87),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z5843,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u57 Z2920 57),Z6944,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4355 u91 91),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5323 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6154 u46 46),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u128 Z3298 128),Z7190,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u15 Z715 15),Z4634,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1791 u39 39),(R Z5476 u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2585 u58 58),Z6482,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3589,Z7425,Z3589,Z3589⟩⟩,⟨⟨(R u4 Z987 4),Z5081,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1974,Z5675,Z1974,Z1974⟩,⟨(R u117 Z2739 117),Z6702,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3799,Z7602,Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32855 ok32855)
